-- Prove2me | Theorems.hex_d9.hex_cd.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_foldr_rename
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.foldr_rename
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:47:30.066232+00:00
-- url     : https://prove2.me/theorems/d9cd942a-e779-5bd0-b392-ad379e6238d2
-- title:
--   Symmetric Form Blocks: foldr rename
-- statement:
--   The Symmetric Form Blocks construction uses the foldr rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PhisBRenameMul.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PhisBRenameMul.lean#L68-L77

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.foldr_rename {τ : Type} {ι : Type*} (l : List ι) (em : σ → τ)
    (f : ι → MvPolynomial σ k →ₗ[k] MvPolynomial σ k) (g : ι → MvPolynomial τ k →ₗ[k] MvPolynomial τ k)
    (h : ∀ i ∈ l, ∀ F, g i (rename em F) = rename em (f i F)) (F : MvPolynomial σ k) :
    (l.foldr (fun i acc => g i ∘ₗ acc) LinearMap.id) (rename em F) =
      rename em ((l.foldr (fun i acc => f i ∘ₗ acc) LinearMap.id) F) := by sorry
