-- Prove2me | Theorems.hex_b9.hex_99.Thm_GlobalTheory_Core_Rk_Pts_RKRoomOver_rkWeakOver
-- name    : GlobalTheory.Core.Rk.Pts.RKRoomOver.rkWeakOver
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:00:31.023162+00:00
-- url     : https://prove2.me/theorems/b9990bbe-e4d5-5e28-a1ac-e928aa43e0fa
-- title:
--   RKRoom Over: rk Weak Over
-- statement:
--   The RKRoom Over construction uses the rk Weak Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L287-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L287-L291

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
open GlobalTheory.Core.Rk.Pts
variable {F : Pts}

theorem GlobalTheory.Core.Rk.Pts.RKRoomOver.rkWeakOver {ε : ℝ} {Tr : ℝ → D7 → Prop} (h : F.RKRoomOver Tr ε) (hε : 0 < ε) : F.RKWeakOver Tr ε := by sorry
