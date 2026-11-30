-- Prove2me | Theorems.hex_8e.hex_a9.Thm_LateralTheory_EtaleFoundations_etale_cup_alexanderWhitney_leibniz_of_ext_and_succ
-- name    : LateralTheory.EtaleFoundations.etale_cup_alexanderWhitney_leibniz_of_ext_and_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:48.713083+00:00
-- url     : https://prove2.me/theorems/8ea97b4e-b2d3-546c-a1ae-c6a2d73b66a3
-- title:
--   Etale Foundations: etale cup alexander Whitney leibniz of ext and succ
-- statement:
--   The Etale Foundations construction uses the etale cup alexander Whitney leibniz of ext and succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCupAlexanderWhitneyLeibnizEvalDegreeZero.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCupAlexanderWhitneyLeibnizEvalDegreeZero.lean#L22-L24

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6c.hex_06.Def_Development_EtaleCohomology_TateTwists_EtaleCochainDifferentialEvaluationDegreeZero
import Definitions.hex_53.hex_53.Def_Development_EtaleCohomology_TateTwists_EtaleCupAlexanderWhitneyLeibnizEvalDegreeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etale_cup_alexanderWhitney_leibniz_of_ext_and_succ (h0 : EtaleSimplicialCochainEqOfEvaluationsAgree) (hs : EtaleAlexanderWhitneyLeibnizPositiveSimplexDegree) :
    EtaleAlexanderWhitneyCupLeibnizRule := by sorry
