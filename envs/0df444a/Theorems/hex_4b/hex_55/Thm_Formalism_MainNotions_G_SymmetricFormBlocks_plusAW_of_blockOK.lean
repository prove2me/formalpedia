-- Prove2me | Theorems.hex_4b.hex_55.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_plusAW_of_blockOK
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.plusAW_of_blockOK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:12:08.233767+00:00
-- url     : https://prove2.me/theorems/4b559939-f7ae-5089-9789-17e231fa6ab0
-- title:
--   Symmetric Form Blocks: plus AW of block OK
-- statement:
--   The Symmetric Form Blocks construction uses the plus AW of block OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PlusAWICondition.lean#L63-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PlusAWICondition.lean#L63-L145

import Definitions.hex_7a.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiSmulRight
import Definitions.hex_e5.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PlusAWICondition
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
open MvPolynomial Finset Formalism.GM.ProjS
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.plusAW_of_blockOK (hB : G.BlockOK) (j : Fin G.T.t → ℕ) (jp : ℕ) (D : ℤ) : RestPlusAW p (r := r) G j jp D := by sorry
