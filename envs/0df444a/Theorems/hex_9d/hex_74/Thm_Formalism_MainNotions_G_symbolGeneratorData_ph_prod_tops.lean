-- Prove2me | Theorems.hex_9d.hex_74.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_prod_tops
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ph_prod_tops
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:25.530824+00:00
-- url     : https://prove2.me/theorems/9d74181e-3040-405f-8309-f6bf4dbbecf6
-- title:
--   symbol Generator Data: ph prod tops
-- statement:
--   The symbol Generator Data construction uses the ph prod tops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L78-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L78-L133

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

theorem Formalism.MainNotions.G.symbolGeneratorData.ph_prod_tops {M : Type*} [CommMonoid M] (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (f : Fin n' → M) :
    ∏ j ∈ Finset.range F.J, ∏ x ∈ nonW F (j : ℤ), f (posOf n' x) = ∏ s ∈ F.TT, f s := by sorry
