-- Prove2me | Theorems.hex_c1.hex_8e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_eS_symm_val
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_symm_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:54:47.230811+00:00
-- url     : https://prove2.me/theorems/c18e0430-d434-542f-ba46-94d2d06de862
-- title:
--   Pf: ea e S symm val
-- statement:
--   The Pf construction uses the ea e S symm val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L17-L17

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_symm_val (x : ZMod (2 * ν)) : ((ea_eS hn).symm x).val = x.val := by sorry
