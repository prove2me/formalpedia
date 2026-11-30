-- Prove2me | Theorems.hex_82.hex_39.Thm_LateralTheory_EtaleFoundations_awleib_ext_pf
-- name    : LateralTheory.EtaleFoundations.awleib_ext_pf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:56:07.300071+00:00
-- url     : https://prove2.me/theorems/82395e26-fc09-51a7-9732-4a5f5d40fc89
-- title:
--   Etale Foundations: awleib ext pf
-- statement:
--   The Etale Foundations construction uses the awleib ext pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCupAlexanderWhitneyLeibnizOfSucc.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCupAlexanderWhitneyLeibnizOfSucc.lean#L9-L26

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_53.hex_53.Def_Development_EtaleCohomology_TateTwists_EtaleCupAlexanderWhitneyLeibnizEvalDegreeZero
import Definitions.hex_7c.hex_50.Def_Development_EtaleCohomology_TateTwists_EtaleCupAlexanderWhitneyLeibnizOfSucc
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

theorem LateralTheory.EtaleFoundations.awleib_ext_pf : EtaleSimplicialCochainEqOfEvaluationsAgree := by sorry
