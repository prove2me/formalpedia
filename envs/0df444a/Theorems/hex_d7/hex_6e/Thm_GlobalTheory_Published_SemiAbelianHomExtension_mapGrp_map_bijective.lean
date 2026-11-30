-- Prove2me | Theorems.hex_d7.hex_6e.Thm_GlobalTheory_Published_SemiAbelianHomExtension_mapGrp_map_bijective
-- name    : GlobalTheory.Published.SemiAbelianHomExtension.mapGrp_map_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:17:49.468804+00:00
-- url     : https://prove2.me/theorems/d76ea742-e885-4f80-aee6-291c2087b21b
-- title:
--   Semi Abelian Hom Extension: map Grp map bijective
-- statement:
--   The Semi Abelian Hom Extension construction uses the map Grp map bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SemiabelianTori/GeometricallyConnectedSplitTorusAff.lean#L73-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SemiabelianTori/GeometricallyConnectedSplitTorusAff.lean#L73-L86

import Mathlib
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsPullbackCompIsoMonHom
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.SemiAbelianHomExtension
open ExtUnique
variable {S U : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S]

theorem GlobalTheory.Published.SemiAbelianHomExtension.mapGrp_map_bijective (h : SemiAbelianHomExtension) (hS : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme S)
    (j : U ⟶ S) [IsOpenImmersion j] [IsDominant j] (G H : Grp (Over S))
    (hG : IsSemiAbelian G.X) (hH : IsSemiAbelian H.X) :
    Function.Bijective ((Over.pullback j).mapGrp.map : (G ⟶ H) → _) := by sorry
