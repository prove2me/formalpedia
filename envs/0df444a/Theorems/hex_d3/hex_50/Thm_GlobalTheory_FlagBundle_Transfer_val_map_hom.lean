-- Prove2me | Theorems.hex_d3.hex_50.Thm_GlobalTheory_FlagBundle_Transfer_val_map_hom
-- name    : GlobalTheory.FlagBundle.Transfer.val_map_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:02:36.516799+00:00
-- url     : https://prove2.me/theorems/d350eb6d-6d10-56d7-9d70-9ef0370f67c3
-- title:
--   Transfer: val map hom
-- statement:
--   The Transfer construction uses the val map hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointCarriesFrameFlagsTransferBetweenFlagBundles.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointCarriesFrameFlagsTransferBetweenFlagBundles.lean#L72-L78

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_f9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundles
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.Transfer
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F]

theorem GlobalTheory.FlagBundle.Transfer.val_map_hom {X Y : Var F} {ψ : X.Fn →ₐ[F] Y.Fn} {f : Y.X ⟶ X.X} (hf : (ratOf X).IsHom (ratOf Y) ψ f)
    {K : Type} [Field K] (p : Sp K ⟶ Y.X) {k : ι → ℕ} {D : Mat m X.Fn}
    (hD : Par k ((ratOf X).O (f (p (IsLocalRing.closedPoint K)))).toSubring D) :
    (D.map ψ).map ((ratOf Y).val p) = D.map ((ratOf X).val (p ≫ f)) := by sorry
