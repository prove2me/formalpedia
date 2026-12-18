-- Prove2me | Theorems.hex_ac.hex_91.Thm_GlobalTheory_T_triple_existence_of_theta
-- name    : GlobalTheory.T.triple_existence_of_theta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T04:15:21.727636+00:00
-- url     : https://prove2.me/theorems/ac91f7cc-c5a3-56ec-91b7-0f89dffa958e
-- title:
--   T: triple existence of theta
-- statement:
--   The T construction uses the triple existence of theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleExistenceOfThetaStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleExistenceOfThetaStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleExistenceOfTheta
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_73.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleExistenceOfThetaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.triple_existence_of_theta : GlobalTheory.Published.HoweDualityReal → GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching → LNe → TriEx := by sorry
