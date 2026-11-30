-- Prove2me | Theorems.hex_56.hex_ed.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restRankL_proved
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restRankL_proved
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:52:18.605562+00:00
-- url     : https://prove2.me/theorems/56ed92c5-30d3-5a1e-9c34-2ab22e3f6156
-- title:
--   Symmetric Form Blocks: rest Rank L proved
-- statement:
--   The Symmetric Form Blocks construction uses the rest Rank L proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestRankLProved.lean#L144-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestRankLProved.lean#L144-L146

import Definitions.hex_f2.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusOf
import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_80.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestRankLProved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restRankL_proved (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst) : RestRankL C0 CE1 CE2 X := by sorry
