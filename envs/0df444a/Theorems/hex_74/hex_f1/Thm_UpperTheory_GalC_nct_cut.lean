-- Prove2me | Theorems.hex_74.hex_f1.Thm_UpperTheory_GalC_nct_cut
-- name    : UpperTheory.GalC.nct_cut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:47:40.528783+00:00
-- url     : https://prove2.me/theorems/74f184c2-923e-5f2d-8720-c22456a27c78
-- title:
--   Gal C: nct cut
-- statement:
--   The Gal C construction uses the nct cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/FactsOfPre.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/FactsOfPre.lean#L23-L28

import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Definitions.hex_ab.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_CompatibilityTiesEigenRestriction
import Definitions.hex_26.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ExistsUnitOneAddGenerator
import Definitions.hex_3a.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleJOfRestricted
import Definitions.hex_3f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrvG6OfAdmissibleStatement
import Definitions.hex_96.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidualRankPartExistsOfJointConditionStatement
import Definitions.hex_c2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralElementsFromIdempotentCoeffsStatement
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMemAdjoin
import Definitions.hex_12.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_FactsOfPre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory Tr
variable {D : D7}
set_option maxHeartbeats 1000000

theorem UpperTheory.GalC.nct_cut (c : CutD D) {x : NChoice D} (h : NChTie D x) : NChTie (cut D c) (nchCut c x) := by sorry
