-- Prove2me | Theorems.hex_4f.hex_77.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_tieE_mul_free
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.tieE_mul_free
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:03:09.552137+00:00
-- url     : https://prove2.me/theorems/4f77ce96-aaf2-412b-8cba-06e6e90f4f10
-- title:
--   Symmetric Form Blocks: tie E mul free
-- statement:
--   The Symmetric Form Blocks construction uses the tie E mul free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PhisBRenameMul.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PhisBRenameMul.lean#L14-L16

import Definitions.hex_8c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusAOf
import Definitions.hex_c9.hex_c7.Def_Formalism_PolynomialDimension_MultinomialDepth_TieOps
import Definitions.hex_38.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBRenameMul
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
open MvPolynomial
variable {k σ : Type} [Field k] {r : ℕ}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.tieE_mul_free (w e : Fin r → σ) (F m : MvPolynomial σ k) :
    Formalism.GM.tieE w e (F * m) = Formalism.GM.tieE w e F * m := by sorry
