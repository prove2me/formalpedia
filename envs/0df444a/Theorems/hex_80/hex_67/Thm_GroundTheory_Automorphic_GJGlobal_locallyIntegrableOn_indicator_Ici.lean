-- Prove2me | Theorems.hex_80.hex_67.Thm_GroundTheory_Automorphic_GJGlobal_locallyIntegrableOn_indicator_Ici
-- name    : GroundTheory.Automorphic.GJGlobal.locallyIntegrableOn_indicator_Ici
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:43:32.404895+00:00
-- url     : https://prove2.me/theorems/8067e6b4-6007-4caa-b7a5-9482178ffb0b
-- title:
--   GJGlobal: locally Integrable On indicator Ici
-- statement:
--   The GJGlobal construction uses the locally Integrable On indicator Ici property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalEntire.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalEntire.lean#L14-L18

import Mathlib
import Definitions.hex_e1.hex_59.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalEntire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
variable {J J' : ℝ → ℂ}

theorem GroundTheory.Automorphic.GJGlobal.locallyIntegrableOn_indicator_Ici (hJ : ContinuousOn J (Ioi 0)) :
    LocallyIntegrableOn ((Ici (1 : ℝ)).indicator J) (Ioi 0) := by sorry
