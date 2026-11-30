-- Prove2me | Theorems.hex_aa.hex_5f.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_position_top
-- name    : Formalism.MainNotions.G.symbolGeneratorData.letter_enum_position_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:15.644188+00:00
-- url     : https://prove2.me/theorems/aa5f7e84-37ae-5930-95ad-c90e98148fda
-- title:
--   symbol Generator Data: letter enum position top
-- statement:
--   The symbol Generator Data construction uses the letter enum position top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L92-L93

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.symbolGeneratorData.letter_enum_position_top (i : Fin (Mj F j)) : posOf n' (eL F j i) ∈ F.TT := by sorry
