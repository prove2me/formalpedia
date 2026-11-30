-- Prove2me | Theorems.hex_be.hex_18.Thm_PositivityTheory_HtPt_Htat_Lie_pt_eq
-- name    : PositivityTheory.HtPt.Htat.Lie.pt_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:05:55.805021+00:00
-- url     : https://prove2.me/theorems/be180afa-992a-5086-9a24-a0e4d56ed233
-- title:
--   Lie: pt eq
-- statement:
--   The Lie construction uses the pt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatLie.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatLie.lean#L75-L77

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_f6.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothGroupTangentLiftStatement
import Definitions.hex_da.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieA
import Definitions.hex_57.hex_0c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieB
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open PositivityTheory.HtPt.Htat.Lie
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]

theorem PositivityTheory.HtPt.Htat.Lie.pt_eq {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (x : Sp R ⟶ S) (g : R') :
    spMap (algebraMap R (Localization.Away g)) ≫ x = ptAt (spMap (algebraMap R R') ≫ x) g := by sorry
