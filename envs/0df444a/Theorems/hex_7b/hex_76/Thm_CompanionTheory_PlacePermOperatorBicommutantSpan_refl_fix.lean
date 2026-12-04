-- Prove2me | Theorems.hex_7b.hex_76.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_refl_fix
-- name    : CompanionTheory.PlacePermOperatorBicommutantSpan.refl_fix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:32:02.484946+00:00
-- url     : https://prove2.me/theorems/7b767500-a726-501d-9076-b8de631147fb
-- title:
--   Place Perm Operator Bicommutant Span: refl fix
-- statement:
--   The Place Perm Operator Bicommutant Span construction uses the refl fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/HfSubSmul.lean#L70-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/HfSubSmul.lean#L70-L89

import Definitions.hex_c4.hex_9d.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_ParAlg
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_4a.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_InclRAlgebraMap
import Definitions.hex_87.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_StLamOf
import Definitions.hex_b1.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_LocalSum
import Definitions.hex_79.hex_c8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianFormDiagonalizesOverFieldStatement
import Mathlib
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor
import Definitions.hex_96.hex_3c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsNormOneUnitShiftStatement
import Definitions.hex_b2.hex_19.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasisStatement
import Definitions.hex_da.hex_21.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_HfSubSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open CompanionTheory CompanionTheory.PlacePermOperatorBicommutantSpan

theorem CompanionTheory.PlacePermOperatorBicommutantSpan.refl_fix : ∀ (S : Type) [CommRing S] (s : S →+* S), (∀ z, s (s z) = z) → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) S), cT s J = J → ∀ (x y : Fin M → S) (lam : S), lam * s lam = 1 → hform s J y y = hform s J x x → IsUnit (hform s J x x) → IsUnit (hform s J x x - s lam * hform s J y x) → ∃ g ∈ UJ s J, (g : Matrix (Fin M) (Fin M) S) *ᵥ x = y ∧ ∀ z, hform s J x z = 0 → hform s J y z = 0 → (g : Matrix (Fin M) (Fin M) S) *ᵥ z = z := by sorry
