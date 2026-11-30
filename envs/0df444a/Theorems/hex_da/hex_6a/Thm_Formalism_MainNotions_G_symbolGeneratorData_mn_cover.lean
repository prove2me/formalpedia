-- Prove2me | Theorems.hex_da.hex_6a.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_cover
-- name    : Formalism.MainNotions.G.symbolGeneratorData.mn_cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:44:37.65899+00:00
-- url     : https://prove2.me/theorems/da6a3f7c-cbae-49df-b791-524390336805
-- title:
--   symbol Generator Data: mn cover
-- statement:
--   The symbol Generator Data construction uses the mn cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LeadingDepthOneMemClosure.lean#L11-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LeadingDepthOneMemClosure.lean#L11-L54

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.G.symbolGeneratorData.mn_cover {n' r : ℕ} [NeZero n'] (F : Frames n' r) (L₁ N₁ : ℕ) (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (x : ℤ)
    (hx : posOf n' x ∈ F.TT) : ∃ j : ℤ, x ∈ F.letters j ∧ ¬ F.IsW j x := by sorry
