-- Prove2me | Theorems.hex_9e.hex_d3.Thm_P2M_GlobalTheory_T_prvG6_of_admissible__5770807e88b6
-- name    : P2M_GlobalTheory_T_prvG6_of_admissible__5770807e88b6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:07:10.80038+00:00
-- url     : https://prove2.me/theorems/9ed30601-6e0c-5d4e-b257-8b20b73f6e50
-- title:
--   P2 M Global Theory T prv G6 of admissible  5770807e88b6: P2 M Global Theory T prv G6 of admissible  5770807e88b6
-- statement:
--   The P2 M Global Theory T prv G6 of admissible  5770807e88b6 construction uses the P2 M Global Theory T prv G6 of admissible  5770807e88b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PrvG6OfAdmStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PrvG6OfAdmStatement.lean#L11-L12

import Definitions.hex_3f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrvG6OfAdmissibleStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_9e.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PrvG6OfAdm
import Definitions.hex_55.hex_13.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PrvG6OfAdmStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_prvG6_of_admissible__5770807e88b6 : ∀ D : D7, _root_.Formalism.MainNotions.SumRepresentations.AdmissibleDatum D → RbEx D → SumRepresentations.ConclusionG6 D := by sorry

alias «GlobalTheory».«T».«prvG6_of_admissible'» := P2M_GlobalTheory_T_prvG6_of_admissible__5770807e88b6
