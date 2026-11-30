-- Prove2me | Theorems.hex_d1.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMono_proof_5d9fed4503cb
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMono_proof_5d9fed4503cb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:46:39.638557+00:00
-- url     : https://prove2.me/theorems/d1262d8a-f422-5842-a684-7d2f139d8606
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit List Mono proof 5d9fed4503cb: P2 M Ground Theory Heights  Heights Analytic Limit List Mono proof 5d9fed4503cb
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit List Mono proof 5d9fed4503cb construction uses the P2 M Ground Theory Heights  Heights Analytic Limit List Mono proof 5d9fed4503cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListMono.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListMono.lean#L12-L22

import Mathlib
import Definitions.hex_56.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListMono
import Definitions.hex_06.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListMonoRaise
import Definitions.hex_72.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListMonoDens
import Definitions.hex_29.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLocDensContOnOpen
import Definitions.hex_de.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StMIntegrableOfDensLe
import Definitions.hex_2c.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StMIntMonoOfDensLe
import Definitions.hex_1e.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListMono
import Theorems.hex_92.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LinearWeights_proof_f4b36411ee7f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMono_proof_5d9fed4503cb (hRaise : ListMonoRaise.Statement) (hDens : ListMonoDens.Statement)
    (hCont : LocDensContOnOpen.Statement) (hInt : MIntegrableOfDensLe.Statement)
    (hMono : MIntMonoOfDensLe.Statement) : ListMono.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«ListMono».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMono_proof_5d9fed4503cb
