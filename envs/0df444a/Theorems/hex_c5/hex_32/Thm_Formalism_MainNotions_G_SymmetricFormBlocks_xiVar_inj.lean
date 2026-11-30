-- Prove2me | Theorems.hex_c5.hex_32.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_xiVar_inj
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.xiVar_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:09:40.670304+00:00
-- url     : https://prove2.me/theorems/c532cc2f-97bf-5525-b589-f747f881881f
-- title:
--   Symmetric Form Blocks: xi Var inj
-- statement:
--   The Symmetric Form Blocks construction uses the xi Var inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestRankLProved.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestRankLProved.lean#L54-L57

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.xiVar_inj : Function.Injective (Formalism.GM.M.xiVar N r G.T.t) := by sorry
