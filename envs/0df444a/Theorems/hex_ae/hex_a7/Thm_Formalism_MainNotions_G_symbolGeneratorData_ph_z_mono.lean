-- Prove2me | Theorems.hex_ae.hex_a7.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_z_mono
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ph_z_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:25:52.117525+00:00
-- url     : https://prove2.me/theorems/aea76e9a-e3f0-505a-9516-784415c42d41
-- title:
--   symbol Generator Data: ph z mono
-- statement:
--   The symbol Generator Data construction uses the ph z mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L58-L67

import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.ph_z_mono (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) {j j' : ℤ} (h : j ≤ j') : F.fr j (r - 1) ≤ F.fr j' (r - 1) := by sorry
