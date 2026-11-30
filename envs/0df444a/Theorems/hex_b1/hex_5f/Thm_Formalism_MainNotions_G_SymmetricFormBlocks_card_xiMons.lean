-- Prove2me | Theorems.hex_b1.hex_5f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_card_xiMons
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.card_xiMons
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:47:25.507142+00:00
-- url     : https://prove2.me/theorems/b15f52a6-d512-5525-88d3-822410b2460d
-- title:
--   Symmetric Form Blocks: card xi Mons
-- statement:
--   The Symmetric Form Blocks construction uses the card xi Mons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestRankLProved.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestRankLProved.lean#L42-L52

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
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.card_xiMons (n : ℕ) : (xiMons (r := r) G n).card ≤ dXi r n := by sorry
