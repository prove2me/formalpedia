-- Prove2me | Theorems.hex_d7.hex_37.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_finrank_zp_le
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.finrank_zp_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:47:43.71199+00:00
-- url     : https://prove2.me/theorems/d737d994-5547-5f0e-a891-0e5d070a3358
-- title:
--   Symmetric Form Blocks: finrank zp le
-- statement:
--   The Symmetric Form Blocks construction uses the finrank zp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestRankLProved.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestRankLProved.lean#L14-L29

import Definitions.hex_f2.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusOf
import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_80.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestRankLProved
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
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.finrank_zp_le {V : Type} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (M : Submodule ℤ_[p] V) (W : Submodule ℚ_[p] V) [FiniteDimensional ℚ_[p] W] (hMW : ∀ x ∈ M, x ∈ W) :
    Module.finrank ℤ_[p] M ≤ Module.finrank ℚ_[p] W := by sorry
