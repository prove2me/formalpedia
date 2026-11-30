-- Prove2me | Theorems.hex_77.hex_00.Thm_GlobalTheory_Published_SemiAbelianHomExtension_Edge_iff_concl
-- name    : GlobalTheory.Published.SemiAbelianHomExtension.Edge.iff_concl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:10:48.733751+00:00
-- url     : https://prove2.me/theorems/7700fec8-e3e6-4546-ba00-d7304c1623a9
-- title:
--   Edge: iff concl
-- statement:
--   The Edge construction uses the iff concl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SemiabelianTori/IsSemiAbelianUnit.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SemiabelianTori/IsSemiAbelianUnit.lean#L20-L23

import Mathlib
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_30.hex_ff.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_IsSemiAbelianUnit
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
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SemiAbelianHomExtension GlobalTheory.Published.SemiAbelianHomExtension.Edge
open GlobalTheory.ExtUnique

theorem GlobalTheory.Published.SemiAbelianHomExtension.Edge.iff_concl : SemiAbelianHomExtension ↔
    ∀ (S : Scheme.{0}) [AlgebraicGeometry.IsNoetherian S], ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme S →
      ∀ (U : S.Opens), Dense (U : Set S) → ∀ (G H : Over S) [GrpObj G] [GrpObj H],
        IsSemiAbelian G → IsSemiAbelian H → Concl U G H := by sorry
