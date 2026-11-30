-- Prove2me | Theorems.hex_c6.hex_3d.Thm_GlobalTheory_CycFr_exists_frame
-- name    : GlobalTheory.CycFr.exists_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:01:12.12353+00:00
-- url     : https://prove2.me/theorems/c63d112c-b4c8-4378-b9b3-07122c3bf336
-- title:
--   Cyc Fr: exists frame
-- statement:
--   The Cyc Fr construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedRootSubOnePow.lean#L178-L630
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedRootSubOnePow.lean#L178-L630

import Mathlib
import Definitions.hex_6b.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MapCSmulMulVec
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_c2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfDvdXPowMul
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicCompletionExtension
import Definitions.hex_8c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntAlgebraMapInjectiveOfCharZero
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeVal
import Definitions.hex_e5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LvlPolyDistinguished
import Definitions.hex_bd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstOfLvlInvariant
import Definitions.hex_a6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootMulPowApprox
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedRootSubOnePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.NB
open GlobalTheory GlobalTheory.CycFr
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[l] O]
open PowerSeries
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[l] O]

theorem GlobalTheory.CycFr.exists_frame [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (Δ : Subgroup ℤ_[l]ˣ) [Finite Δ] (u : ℤ_[l]ˣ) (ξ : O⟦X⟧) (hl2 : l ≠ 2) (hl : ¬ IsUnit (l : O))
    (hζ : ∃ ζ : O, IsPrimitiveRoot ζ l) (hξ : Associated ξ (X ^ Nat.card Δ))
    (hinv : ∀ δ ∈ Δ, _root_.GlobalTheory.CycFr.act O (δ : ℤ_[l]) ξ = ξ)
    (hu : Associated ((u : ℤ_[l]) - 1) (l : ℤ_[l])) :
    ∃ (R : _root_.GlobalTheory.NB.Fr l O) (j : O⟦X⟧ →ₐ[O] O⟦X⟧), j X = ξ ∧ Function.Injective j ∧
      (∀ a, (∃ b, j b = a) ↔ ∀ δ ∈ Δ, _root_.GlobalTheory.CycFr.act O (δ : ℤ_[l]) a = a) ∧
      (∀ a, j (R.φ a) = _root_.GlobalTheory.CycFr.act O (l : ℤ_[l]) (j a)) ∧
      (∀ a, j (R.γ a) = _root_.GlobalTheory.CycFr.act O (u : ℤ_[l]) (j a)) ∧
      (R.χ : O) = algebraMap ℤ_[l] O u ∧ R.s = Nat.card Δ ∧
      Associated (j R.E) (_root_.GlobalTheory.CycFr.lvl l O 0) ∧
      ∀ τ, ∃ ζ : O, IsPrimitiveRoot ζ l ∧ X - C (ζ - 1) ∣ ξ - C (R.ϖ τ) := by sorry
