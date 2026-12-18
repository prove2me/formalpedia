-- Prove2me | Theorems.hex_c0.hex_9f.Thm_GlobalTheory_T_series_ref_of_decay_artin_ray_seriesRat
-- name    : GlobalTheory.T.series_ref_of_decay_artin_ray_seriesRat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:07:30.541634+00:00
-- url     : https://prove2.me/theorems/c09ff361-e692-5f97-9232-1c33b5f2c517
-- title:
--   T: series ref of decay artin ray series Rat
-- statement:
--   The T construction uses the series ref of decay artin ray series Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PointCasesStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PointCasesStatement.lean#L11-L12

import Definitions.hex_0d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSeriesOfReciprocityHypothesesStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_dd.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExpAlgOfSerAlg
import Definitions.hex_c4.hex_e5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PointCases
import Definitions.hex_d9.hex_cf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PointCasesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.series_ref_of_decay_artin_ray_seriesRat : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.RayClassFieldSt → GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels.SeriesRat → _root_.GlobalTheory.BigOn.Exp.SerRefAlt := by sorry
