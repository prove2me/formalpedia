-- Prove2me | Theorems.hex_88.hex_5e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_vsc
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_vsc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:29:25.293592+00:00
-- url     : https://prove2.me/theorems/885e7a16-4cb7-5c96-842f-f6761b116206
-- title:
--   Pf: v Ge K vsc
-- statement:
--   The Pf construction uses the v Ge K vsc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/YEPEComm.lean#L125-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/YEPEComm.lean#L125-L125

import Definitions.hex_0b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AofUpdate
import Definitions.hex_2b.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_YEPEComm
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
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
variable (X)
variable {X}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_vsc (g : ℝ) : X.vGeK (X.vsc g) g := by sorry
