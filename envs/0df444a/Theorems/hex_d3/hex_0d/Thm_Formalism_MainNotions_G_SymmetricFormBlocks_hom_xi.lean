-- Prove2me | Theorems.hex_d3.hex_0d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_hom_xi
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.hom_xi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:55:16.72058+00:00
-- url     : https://prove2.me/theorems/d30db0f0-a4d5-55b3-99db-2aecaed0ac4c
-- title:
--   Symmetric Form Blocks: hom xi
-- statement:
--   The Symmetric Form Blocks construction uses the hom xi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L92-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L92-L114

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.hom_xi (a : Fin (N + 1)) (b : ℕ) (g : MvPolynomial (M.BVar N r G.T.t) ℚ_[p])
    (hg : g ∈ M.XiPolZ p N r G.T.t b) :
    IsWeightedHomogeneous (wL (r := r) G a) g (if Fin.last N = a then b else 0) := by sorry
