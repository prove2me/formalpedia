-- Prove2me | Theorems.hex_9a.hex_a6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_modsub
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_modsub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:24:58.609135+00:00
-- url     : https://prove2.me/theorems/9aa622f0-63fb-51c7-9da6-78859c19b954
-- title:
--   Pf: nc modsub
-- statement:
--   The Pf construction uses the nc modsub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcModsub.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcModsub.lean#L11-L23

import Definitions.hex_2f.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GrowthExclusionSumEq
import Definitions.hex_e4.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcModsub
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
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_modsub (a b e' n : ℕ) (ha : a < n) (hb : b < n) (he : e' < n) (h : (a + e') % n = b) :
    (b + n - a) % n = e' := by sorry
