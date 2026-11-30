-- Prove2me | Theorems.hex_b9.hex_2e.Thm_DualFramesAlt_BlockProductRing_prod_div_block
-- name    : DualFramesAlt.BlockProductRing.prod_div_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:16:11.113037+00:00
-- url     : https://prove2.me/theorems/b92e35fe-6dee-58f8-92c0-32e128e21b5b
-- title:
--   Block Product Ring: prod div block
-- statement:
--   The Block Product Ring construction uses the prod div block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/BlockProductRing.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/BlockProductRing.lean#L8-L20

import Mathlib
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Definitions.hex_73.hex_5c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_BlockProductRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.BlockProductRing
open PowerSeries

theorem DualFramesAlt.BlockProductRing.prod_div_block {M : Type*} [CommMonoid M] (m : ℕ) (hm : 0 < m) (g : ℕ → M) (e : ℕ) :
    ∏ k ∈ Finset.range (m * e), g (k / m) = ∏ j ∈ Finset.range e, g j ^ m := by sorry
