-- Prove2me | Theorems.hex_58.hex_15.Thm_P2M_Formalism_MainNotions_G_SymmetricFormBlocks_zsmul_eq__0755b212a99b
-- name    : P2M_Formalism_MainNotions_G_SymmetricFormBlocks_zsmul_eq__0755b212a99b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:21:31.259641+00:00
-- url     : https://prove2.me/theorems/5815b7f1-89c0-5898-996a-1e5804ba92d9
-- title:
--   P2 M Formalism Main Notions G Symmetric Form Blocks zsmul eq  0755b212a99b: P2 M Formalism Main Notions G Symmetric Form Blocks zsmul eq  0755b212a99b
-- statement:
--   The P2 M Formalism Main Notions G Symmetric Form Blocks zsmul eq  0755b212a99b construction uses the P2 M Formalism Main Notions G Symmetric Form Blocks zsmul eq  0755b212a99b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/OrthSplitOfMin.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/OrthSplitOfMin.lean#L24-L25

import Definitions.hex_b0.hex_e7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthBasisLatOf
import Definitions.hex_ea.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthSplitOfMin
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

theorem P2M_Formalism_MainNotions_G_SymmetricFormBlocks_zsmul_eq__0755b212a99b {p : ℕ} [Fact p.Prime] {σ : Type} (c : ℤ_[p]) (u : MvPolynomial σ ℚ_[p]) :
    c • u = (c : ℚ_[p]) • u := by sorry

alias «Formalism».«MainNotions».«G».«SymmetricFormBlocks».«zsmul_eq'» := P2M_Formalism_MainNotions_G_SymmetricFormBlocks_zsmul_eq__0755b212a99b
