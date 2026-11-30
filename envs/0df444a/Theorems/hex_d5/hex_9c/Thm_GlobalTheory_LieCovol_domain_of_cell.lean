-- Prove2me | Theorems.hex_d5.hex_9c.Thm_GlobalTheory_LieCovol_domain_of_cell
-- name    : GlobalTheory.LieCovol.domain_of_cell
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:41:06.588052+00:00
-- url     : https://prove2.me/theorems/d59c4d7f-cffb-4b59-8cb4-24695ca477e5
-- title:
--   Lie Covol: domain of cell
-- statement:
--   The Lie Covol construction uses the domain of cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L627-L777
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L627-L777

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LieCovol.domain_of_cell [NumberField K] (ι : Type) [Fintype ι] (τ : ι → (K →+* ℂ)) {Z U : Matrix (Fin N) (Fin N) K}
    {R : Finset (Fin N × Fin N)} (B : ℝ) (Bv : ι → ℝ) (hτ : ∀ w : InfinitePlace K, ∃! v, InfinitePlace.mk (τ v) = w)
    (hrk : finrank ℚ K = 2 * Fintype.card ι) (hU : IsUpUni U) (hZ : EntIn ⊤ Z)
    (hBv : ∀ (t : ℕ) (I J : Fin t → Fin N) (v : ι), ‖τ v ((Z.submatrix I J).det)‖ ≤ Bv v)
    (hprod : ∏ v, max 1 (Bv v) ≤ B) (hR : ∀ q ∈ R, q.1 < q.2)
    (hc : ∀ x, x ∈ lieU Z ↔ ∀ i j, (i, j) ∉ R → (U * x * U⁻¹) i j = 0) (Λ : Submodule ℤ (ι → R → ℂ))
    (hΛ : ∀ c, c ∈ Λ ↔ ∃ x ∈ lieU Z, EntIn ⊤ x ∧ ∀ v (q : R), c v q = τ v ((U * x * U⁻¹) q.1.1 q.1.2)) :
    ∃ Ω : Set (ι → R → ℂ), MeasurableSet Ω ∧ IsAddFundamentalDomain Λ Ω volume ∧ volume Ω ≤
      ENNReal.ofReal ((|(discr K : ℝ)| ^ (1 / 2 : ℝ)) ^ (N ^ 2) *
        ((4 * (N : ℝ) ^ 2) ^ (Fintype.card ι) * B ^ 4) ^ (N ^ 2)) := by sorry
