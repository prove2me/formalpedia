-- Prove2me | Theorems.hex_9a.hex_f1.Thm_GlobalTheory_IntFam_CoordPow_degenerationTriplePoint_eq_lift
-- name    : GlobalTheory.IntFam.CoordPow.degenerationTriplePoint_eq_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:37:06.629833+00:00
-- url     : https://prove2.me/theorems/9af118db-bb7d-5ca3-9a80-9635f77be873
-- title:
--   Coord Pow: degeneration Triple Point eq lift
-- statement:
--   The Coord Pow construction uses the degeneration Triple Point eq lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MultiplierPowerUnitConstant.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MultiplierPowerUnitConstant.lean#L103-L105

import Mathlib
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
import Definitions.hex_84.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplierPowerUnitConstant
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IntFam
noncomputable section
open GlobalTheory GlobalTheory.IntFam GlobalTheory.IntFam.CoordPow
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
omit [IsLocalRing R]

theorem GlobalTheory.IntFam.CoordPow.degenerationTriplePoint_eq_lift (D : DegPre R) (a a' b : D.X) :
    D.pt3 a a' b = jK R ≫ (lift (D.c a) (lift (D.c a') (D.c b))).left := by sorry
