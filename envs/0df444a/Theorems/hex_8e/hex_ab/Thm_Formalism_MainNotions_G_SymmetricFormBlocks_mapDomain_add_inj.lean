-- Prove2me | Theorems.hex_8e.hex_ab.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_mapDomain_add_inj
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.mapDomain_add_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:01:45.139365+00:00
-- url     : https://prove2.me/theorems/8eabe235-a29f-4792-be79-f6f27864cde7
-- title:
--   Symmetric Form Blocks: map Domain add inj
-- statement:
--   The Symmetric Form Blocks construction uses the map Domain add inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MfacMapDomainAdd.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MfacMapDomainAdd.lean#L14-L22

import Definitions.hex_38.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBRenameMul
import Definitions.hex_1b.hex_6d.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_RemoveS
import Definitions.hex_a2.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MfacMapDomainAdd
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
variable {k σ τ : Type} [Field k] [DecidableEq σ] [DecidableEq τ]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.mapDomain_add_inj (e : τ → σ) (he : Function.Injective e) (a b : τ →₀ ℕ) (β β' : σ →₀ ℕ)
    (hβ : ∀ x, β (e x) = 0) (hβ' : ∀ x, β' (e x) = 0)
    (h : Finsupp.mapDomain e a + β = Finsupp.mapDomain e b + β') : a = b ∧ β = β' := by sorry
