-- Prove2me | Theorems.hex_a5.hex_b4.Thm_UpperTheory_GalN_V_Win_eisenstein_trace_difference_log_bound
-- name    : UpperTheory.GalN.V.Win.eisenstein_trace_difference_log_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T16:03:18.338979+00:00
-- url     : https://prove2.me/theorems/a5b49460-50b8-532b-960d-3ee0fdb10349
-- title:
--   Win: eisenstein trace difference log bound
-- statement:
--   The Win construction uses the eisenstein trace difference log bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/FrobeniusTraceCountBoundOfRatEigensystemCount.lean#L237-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/FrobeniusTraceCountBoundOfRatEigensystemCount.lean#L237-L315

import Definitions.hex_2a.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_WinDefs
import Definitions.hex_f0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Classifies
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
import Definitions.hex_30.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIntEqProdOfGaloisPermutedIntegral
import Definitions.hex_72.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdicNormProdLeProdOfInjectiveClasses
import Definitions.hex_26.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MapTraceEqSumRootsOfCharpolyMap
import Definitions.hex_3c.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FrobeniusPowResDegPlaceNorm
import Definitions.hex_71.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdmissibleOfNewformAttached
import Definitions.hex_e7.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockConjugateRankThreeRep
import Definitions.hex_a1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LadicCharacterRestrictCmFieldEqCyclotomicPow
import Definitions.hex_ce.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LevelTwistCyclotomicPow
import Definitions.hex_6b.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsIrrTwistAndRepIsoOfTwistRepIso
import Definitions.hex_4c.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CqStmt
import Definitions.hex_5a.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_FrobeniusTraceCountBoundOfRatEigensystemCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Br
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V UpperTheory.GalN.V.Win
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af

theorem UpperTheory.GalN.V.Win.eisenstein_trace_difference_log_bound :
    ∀ (q e k : ℕ), 7 ≤ q → 1 ≤ e → 0 < k → ∀ z t : ℂ, z ^ k = 1 → ‖t‖ ≤ Real.sqrt q + 2 → IsIntegral ℤ ((q : ℂ) ^ e * t) → t ≠ eis3 q e z ∧ IsIntegral ℤ ((q : ℂ) ^ e * (t - eis3 q e z)) ∧ Real.log ‖(q : ℂ) ^ e * (t - eis3 q e z)‖ ≤ 2 * e * Real.log q + 1 := by sorry
