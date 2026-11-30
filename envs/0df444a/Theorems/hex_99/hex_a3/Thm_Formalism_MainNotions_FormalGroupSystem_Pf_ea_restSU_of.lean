-- Prove2me | Theorems.hex_99.hex_a3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_restSU_of
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_restSU_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:26:44.404058+00:00
-- url     : https://prove2.me/theorems/99a37340-54a3-51ff-99e6-63e6fd798672
-- title:
--   Pf: ea rest SU of
-- statement:
--   The Pf construction uses the ea rest SU of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpV.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaRestSExpV.lean#L28-L42

import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Definitions.hex_93.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AtPiEqRescale
import Definitions.hex_38.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpV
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
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_restSU_of (X : Sys p) (Y : Pend X) (hE : ea_RestSExpV X) : ea_RestSU X Y := by sorry
