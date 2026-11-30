-- Prove2me | Theorems.hex_84.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HermNorm_pointOfC_apply_7f38c2b360f6
-- name    : P2M_GroundTheory_Heights__Heights_HermNorm_pointOfC_apply_7f38c2b360f6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:18:48.687045+00:00
-- url     : https://prove2.me/theorems/8447d4fd-2f18-574f-9ec9-f7e31422072e
-- title:
--   P2 M Ground Theory Heights  Heights Herm Norm point Of C apply 7f38c2b360f6: P2 M Ground Theory Heights  Heights Herm Norm point Of C apply 7f38c2b360f6
-- statement:
--   The P2 M Ground Theory Heights  Heights Herm Norm point Of C apply 7f38c2b360f6 construction uses the P2 M Ground Theory Heights  Heights Herm Norm point Of C apply 7f38c2b360f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeSmoothLocalGraph.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeSmoothLocalGraph.lean#L62-L63

import Mathlib
import Definitions.hex_b8.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeSmoothLocalGraph
import Definitions.hex_a6.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPolyLocalGenerators
import Definitions.hex_b0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsHolomorphicImplicitGraph
import Definitions.hex_a3.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLocalMass
import Definitions.hex_cc.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeSmoothLocalGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Module
noncomputable section
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HermNorm_pointOfC_apply_7f38c2b360f6 (h : HermNorm n) (v : EuclideanSpace ℂ (Fin n)) :
    h.pointOfC v = h.pointOf v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HermNorm».«pointOfC_apply» := P2M_GroundTheory_Heights__Heights_HermNorm_pointOfC_apply_7f38c2b360f6
