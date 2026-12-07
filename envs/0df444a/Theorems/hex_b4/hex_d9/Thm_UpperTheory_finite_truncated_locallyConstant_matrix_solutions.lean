-- Prove2me | Theorems.hex_b4.hex_d9.Thm_UpperTheory_finite_truncated_locallyConstant_matrix_solutions
-- name    : UpperTheory.finite_truncated_locallyConstant_matrix_solutions
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:14:18.736816+00:00
-- url     : https://prove2.me/theorems/b4d98052-9df5-58ea-8b5f-17b1fd1d54bb
-- title:
--   Upper Theory: finite truncated locally Constant matrix solutions
-- statement:
--   The Upper Theory construction uses the finite truncated locally Constant matrix solutions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SelmerModuleFiniteness/FiniteTruncatedLocallyConstantMatrixSolutions.lean#L198-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SelmerModuleFiniteness/FiniteTruncatedLocallyConstantMatrixSolutions.lean#L198-L250

import Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
import Definitions.hex_1d.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_SolCnt
import Definitions.hex_78.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SelmerModuleFiniteness_FiniteTruncatedLocallyConstantMatrixSolutions
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2

theorem UpperTheory.finite_truncated_locallyConstant_matrix_solutions :
    ∀ (K : Type) [Field K] [Finite K] (n : ℕ) (Γ X J : Type) [TopologicalSpace Γ] (φ : Γ → X) (Φ : (X → Matrix (Fin n) (Fin n) (PowerSeries K)) →ₗ[PowerSeries K] (J → PowerSeries K)) (B : Submodule (PowerSeries K) (X → Matrix (Fin n) (Fin n) (PowerSeries K))) (Sol : ∀ m : ℕ, Set (X → Matrix (Fin n) (Fin n) (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ m}))), (∀ m fb, fb ∈ Sol m ↔ (∀ i j, IsLocallyConstant fun g => fb (φ g) i j) ∧ ∃ f : X → Matrix (Fin n) (Fin n) (PowerSeries K), (∀ y, (f y).map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ m})) = fb y) ∧ ∀ j, Φ f j ∈ Ideal.span {(PowerSeries.X : PowerSeries K) ^ m}) → (Sol 1).Finite → (∀ f ∈ B, (∀ i j, AdicCont (Ideal.span {(PowerSeries.X : PowerSeries K)}) fun g => f (φ g) i j) ∧ Φ f = 0) → (∀ f : X → Matrix (Fin n) (Fin n) (PowerSeries K), (∀ i j, AdicCont (Ideal.span {(PowerSeries.X : PowerSeries K)}) fun g => f (φ g) i j) → Φ f = 0 → ∃ s : ℕ, (PowerSeries.X : PowerSeries K) ^ s • f ∈ B) → ∃ e : ℕ, ∀ m : ℕ, (Sol m).Finite ∧ ((fun fb => fb ∘ φ) '' Sol m).ncard ≤ ((fun (f : X → Matrix (Fin n) (Fin n) (PowerSeries K)) (g : Γ) => (f (φ g)).map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ m}))) '' (B : Set _)).ncard * Nat.card K ^ e := by sorry
