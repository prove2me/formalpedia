-- Prove2me | Theorems.hex_88.hex_4b.Thm_GlobalTheory_CharRead_exists_unitary_of_trace_eq
-- name    : GlobalTheory.CharRead.exists_unitary_of_trace_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:22:42.545612+00:00
-- url     : https://prove2.me/theorems/884b4b45-41ab-56af-bbf6-915ef7bad8a6
-- title:
--   Char Read: exists unitary of trace eq
-- statement:
--   The Char Read construction uses the exists unitary of trace eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsUnitaryOfTraceEq.lean#L194-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsUnitaryOfTraceEq.lean#L194-L241

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_c7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGramStatement
import Definitions.hex_f2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitaryStatement
import Definitions.hex_a1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletionStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvarianceStatement
import Definitions.hex_a9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgreeStatement
import Definitions.hex_08.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizerStatement
import Definitions.hex_27.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompatStatement
import Definitions.hex_03.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsWeightZeroSectionOfPeriodSpaceFunctionStatement
import Definitions.hex_34.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfSpanEqTop
import Definitions.hex_5a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryOfTraceEq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.Member
open scoped TensorProduct Matrix
open GlobalTheory.CompRat
open GlobalTheory GlobalTheory.CharRead
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]

theorem GlobalTheory.CharRead.exists_unitary_of_trace_eq {La : Type} [AddCommGroup La] [Module (𝓞 E) La]
    (Λ Λ' : Submodule (𝓞 E) (Fin n → E)) (hΛ : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (hΛ' : Submodule.span E (Λ' : Set (Fin n → E)) = ⊤) (φ : La ≃ₗ[𝓞 E] Λ) (φ' : La ≃ₗ[𝓞 E] Λ')
    (G : Matrix (Fin n) (Fin n) E) (ξ : E) (hξ : ξ ≠ 0)
    (h : ∀ a b, Algebra.trace ℚ E (ξ * herm G (φ a : Fin n → E) (φ b)) =
      Algebra.trace ℚ E (ξ * herm G (φ' a : Fin n → E) (φ' b))) :
    ∃ δ : GL (Fin n) E, (∀ a, (δ : Matrix (Fin n) (Fin n) E) *ᵥ (φ a : Fin n → E) = φ' a) ∧
      (∀ v, v ∈ Λ ↔ (δ : Matrix (Fin n) (Fin n) E) *ᵥ v ∈ Λ') ∧
      ∀ u v, herm G ((δ : Matrix (Fin n) (Fin n) E) *ᵥ u) ((δ : Matrix (Fin n) (Fin n) E) *ᵥ v) = herm G u v := by sorry
