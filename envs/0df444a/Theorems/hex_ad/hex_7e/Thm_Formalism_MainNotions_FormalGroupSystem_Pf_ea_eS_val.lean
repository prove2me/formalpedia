-- Prove2me | Theorems.hex_ad.hex_7e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_eS_val
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:41:54.502611+00:00
-- url     : https://prove2.me/theorems/ad7e54cc-bed5-5d08-ab55-83abb6dff1cc
-- title:
--   Pf: ea e S val
-- statement:
--   The Pf construction uses the ea e S val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L13-L15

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_val (s : Fin n') : (ea_eS hn s).val = s.val := by sorry
