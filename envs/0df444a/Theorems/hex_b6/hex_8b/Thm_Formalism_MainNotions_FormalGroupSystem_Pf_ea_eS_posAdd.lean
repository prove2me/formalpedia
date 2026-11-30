-- Prove2me | Theorems.hex_b6.hex_8b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_eS_posAdd
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_posAdd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:29:44.221949+00:00
-- url     : https://prove2.me/theorems/b68b8d99-1abe-557d-ac95-dcb9ccb90bb2
-- title:
--   Pf: ea e S pos Add
-- statement:
--   The Pf construction uses the ea e S pos Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L19-L22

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_posAdd (s : Fin n') (k : ℕ) : ea_eS hn (posAdd s k) = ea_eS hn s + (k : ZMod (2 * ν)) := by sorry
