-- Prove2me | Theorems.hex_6d.hex_f2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_eO_zero_of_vpK_zero
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.eO_zero_of_vpK_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:26:03.027789+00:00
-- url     : https://prove2.me/theorems/6df25fcf-3b78-50d9-952c-fbfee313d1c9
-- title:
--   Pf: e O zero of vp K zero
-- statement:
--   The Pf construction uses the e O zero of vp K zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ValuationBoundAdd.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ValuationBoundAdd.lean#L147-L151

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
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
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
include Y

theorem Formalism.MainNotions.FormalGroupSystem.Pf.eO_zero_of_vpK_zero (h0 : vpK X = 0) : X.eO = 0 := by sorry
