-- Prove2me | Theorems.hex_c5.hex_b6.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_zLet_last
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.zLet_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:59.51342+00:00
-- url     : https://prove2.me/theorems/c5b6c5a7-9232-5bd5-8c81-5cb6aa3e7b42
-- title:
--   Symmetric Form Blocks: z Let last
-- statement:
--   The Symmetric Form Blocks construction uses the z Let last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L36-L37

import Definitions.hex_98.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfValuationBound
import Definitions.hex_71.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SLetCastSucc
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
open MvPolynomial Finset Formalism.GM Formalism.GM.M
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.zLet_last : zLet G (Fin.last G.T.t) = Fin.castSucc G.uPos := by sorry
