-- Prove2me | Theorems.hex_79.hex_73.Thm_Formalism_MainNotions_G_symbolGeneratorData_even_of_lower_letter
-- name    : Formalism.MainNotions.G.symbolGeneratorData.even_of_lower_letter
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:15.286299+00:00
-- url     : https://prove2.me/theorems/79732340-aaa0-5486-bb29-7cd74690899c
-- title:
--   symbol Generator Data: even of lower letter
-- statement:
--   The symbol Generator Data construction uses the even of lower letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L74-L89

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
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
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.even_of_lower_letter (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (j x : ℤ) (hx : x ∈ F.letters j) (hW : F.IsW j x) : Even x := by sorry
