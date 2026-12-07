-- Prove2me | Theorems.hex_82.hex_58.Thm_GlobalTheory_FlagBundle_coBear_swap
-- name    : GlobalTheory.FlagBundle.coBear_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:31:35.38835+00:00
-- url     : https://prove2.me/theorems/8258752e-9663-5b27-8e02-80fa0f18a8aa
-- title:
--   Flag Bundle: co Bear swap
-- statement:
--   The Flag Bundle construction uses the co Bear swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagBundlePointAtGenericLiftImage.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagBundlePointAtGenericLiftImage.lean#L20-L26

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_15.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointsCarryCommonFlagSpectrumMapFieldExtStatement
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPointCarriesFrameFlagsOwnFrameStatement
import Definitions.hex_79.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfBearCommonFullFlagStatement
import Definitions.hex_d7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagBundlePointAtGenericLiftImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagBundle

theorem GlobalTheory.FlagBundle.coBear_swap {F : Type} [Field F] {ι : Type} {m : ι → ℕ} {X Y₁ Y₂ : Var F} {Eb : Fr (ratOf X) m 0}
    {S₁ : Fr (ratOf Y₁) m m} {φ₁ : X.Fn →ₐ[F] Y₁.Fn} {S₂ : Fr (ratOf Y₂) m m} {φ₂ : X.Fn →ₐ[F] Y₂.Fn}
    {K : Type} [Field K] {x x' : Sp K ⟶ X.X} {p₁ : Sp K ⟶ Y₁.X} {p₂ : Sp K ⟶ Y₂.X}
    (h : CoBear Eb S₁ φ₁ S₂ φ₂ x p₁ p₂) (hx : x = x') : CoBear Eb S₂ φ₂ S₁ φ₁ x' p₂ p₁ := by sorry
