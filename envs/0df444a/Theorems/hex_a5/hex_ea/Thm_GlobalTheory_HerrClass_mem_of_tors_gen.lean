-- Prove2me | Theorems.hex_a5.hex_ea.Thm_GlobalTheory_HerrClass_mem_of_tors_gen
-- name    : GlobalTheory.HerrClass.mem_of_tors_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:15:41.806858+00:00
-- url     : https://prove2.me/theorems/a5ea5ae0-29ce-4889-9256-77b2373c549d
-- title:
--   Herr Class: mem of tors gen
-- statement:
--   The Herr Class construction uses the mem of tors gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceLocalLatticeRepresentationSpace.lean#L499-L537
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceLocalLatticeRepresentationSpace.lean#L499-L537

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.HerrClass.mem_of_tors_gen {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
    (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) (hH : Hinf K ≤ GK K) {j₀ N d : ℕ}
    (hj : Lev l j₀) (hN : ¬ l ∣ N) (hd : ¬ l ∣ d)
    (hpow : ∀ g ∈ GK K, ‖(χ g : ℚ_[l]) ^ N - 1‖ ≤ (l : ℝ) ^ (-(j₀ : ℤ)))
    (hNd : ∀ g ∈ GK K, χ g ^ N = 1 → χ g ^ d = 1)
    (U : Subgroup ↥(GK K)) (hU : IsClosed (U : Set ↥(GK K)))
    (htor : ∀ g : ↥(GK K), χ g ^ N = 1 → g ∈ U) (γ : ↥(GK K)) (hγU : γ ∈ U)
    (hγ : ∀ g : ↥(GK K), ‖(χ g : ℚ_[l]) ^ d - 1‖ ≤ ‖(χ γ : ℚ_[l]) ^ d - 1‖) (g : ↥(GK K)) :
    g ∈ U := by sorry
