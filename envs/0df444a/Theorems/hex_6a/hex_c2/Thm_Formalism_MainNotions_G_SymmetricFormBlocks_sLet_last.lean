-- Prove2me | Theorems.hex_6a.hex_c2.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_sLet_last
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.sLet_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:52:33.22216+00:00
-- url     : https://prove2.me/theorems/6ac20d21-584d-55f7-9811-d31dcf0551bc
-- title:
--   Symmetric Form Blocks: s Let last
-- statement:
--   The Symmetric Form Blocks construction uses the s Let last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L42-L43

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.sLet_last : sLet G (Fin.last G.T.t) = Fin.last N := by sorry
