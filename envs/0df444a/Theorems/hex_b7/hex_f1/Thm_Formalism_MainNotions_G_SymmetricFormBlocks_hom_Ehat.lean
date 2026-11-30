-- Prove2me | Theorems.hex_b7.hex_f1.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_hom_Ehat
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.hom_Ehat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:33.352131+00:00
-- url     : https://prove2.me/theorems/b7f19908-9c6e-5c9b-8c92-24e7ba9f4ce1
-- title:
--   Symmetric Form Blocks: hom Ehat
-- statement:
--   The Symmetric Form Blocks construction uses the hom Ehat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L45-L57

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.hom_Ehat (a : Fin (N + 1)) (i : Fin G.T.t) :
    IsWeightedHomogeneous (wL (r := r) G a) (G.Ehat p (r := r) i)
      ((if M.finPos N (G.T.pos i) = a then 1 else 0) + (if M.finPos N (G.T.pos i + 1) = a then 1 else 0)) := by sorry
