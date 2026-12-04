-- Prove2me | Theorems.hex_bd.hex_ea.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_block_valuation_Zp_of_numeric_bound
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.block_valuation_Zp_of_numeric_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:47:34.214029+00:00
-- url     : https://prove2.me/theorems/bdea294b-b80d-50eb-9fcc-7f26d53a314b
-- title:
--   Symmetric Form Blocks: block valuation Zp of numeric bound
-- statement:
--   The Symmetric Form Blocks construction uses the block valuation Zp of numeric bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BlockValuationZpOfNumericBound.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BlockValuationZpOfNumericBound.lean#L31-L33

import Definitions.hex_71.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SLetCastSucc
import Definitions.hex_3c.hex_64.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfNumericBound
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.block_valuation_Zp_of_numeric_bound {CYb Cde Ck CD Cb Cc : ℝ} (hCYb : 1 ≤ CYb) (hCE1 : 0 ≤ CE1) (hCE2 : 0 ≤ CE2)
    (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X) (hV : RestValNum C0 CE1 CE2 X) : BlockBoundIntegers C0 CE1 CE2 X := by sorry
