-- Prove2me | Theorems.hex_bc.hex_56.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_mem_nonW
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ph_mem_nonW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:41:32.619225+00:00
-- url     : https://prove2.me/theorems/bc56d3b1-cee7-4b9a-bec1-5d8e81189fe4
-- title:
--   symbol Generator Data: ph mem non W
-- statement:
--   The symbol Generator Data construction uses the ph mem non W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L69-L76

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

theorem Formalism.MainNotions.G.symbolGeneratorData.ph_mem_nonW (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (j x : ℤ) :
    x ∈ nonW F j ↔ F.fr (j - 1) (r - 1) < x ∧ x ≤ F.fr j (r - 1) ∧ posOf n' x ∈ F.TT := by sorry
