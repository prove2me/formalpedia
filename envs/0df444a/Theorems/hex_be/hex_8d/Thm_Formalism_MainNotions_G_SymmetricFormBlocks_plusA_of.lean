-- Prove2me | Theorems.hex_be.hex_8d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_plusA_of
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.plusA_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:52:54.443005+00:00
-- url     : https://prove2.me/theorems/be8d20df-e84e-50fa-b777-fb52d4034605
-- title:
--   Symmetric Form Blocks: plus A of
-- statement:
--   The Symmetric Form Blocks construction uses the plus A of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestPlusAOf.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestPlusAOf.lean#L18-L27

import Definitions.hex_80.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestRankLProved
import Definitions.hex_8c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusAOf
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.plusA_of (j : Fin G.T.t → ℕ) (jp : ℕ) (D : ℤ) (h : RestPlusAW p (r := r) G j jp D) :
    Formalism.GM.M.bad p (bePhi p (r := r) G j jp) (Ljj p (r := r) G j jp) D ≤ badY p (r := r) G j jp D * dXi r (G.B - jp) := by sorry
