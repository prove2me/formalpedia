-- Prove2me | Theorems.hex_53.hex_1c.Thm_GlobalTheory_ShFam_Hor_differentiableOn_finset_prod
-- name    : GlobalTheory.ShFam.Hor.differentiableOn_finset_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:23:27.378258+00:00
-- url     : https://prove2.me/theorems/531c5724-e011-50f1-9d84-0b1436eceb11
-- title:
--   Hor: differentiable On finset prod
-- statement:
--   The Hor construction uses the differentiable On finset prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalFunctionMatrixRelation.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalFunctionMatrixRelation.lean#L96-L103

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_f6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinatePolynomialBoundStatement
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverseStatement
import Definitions.hex_2c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOneStatement
import Definitions.hex_f4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstantPeriodMarkingUniversalCoverStatement
import Definitions.hex_3f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExactStatement
import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalFunctionMatrixRelation
import Theorems.hex_a1.hex_b8.Thm_GlobalTheory_SharpBundle_differentiableOn_finset_prod
import Theorems.hex_9a.hex_16.Thm_GlobalTheory_TorsionHolomorphic_differentiableOn_finset_prod
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor

theorem GlobalTheory.ShFam.Hor.differentiableOn_finset_prod {V J : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : Finset J} {f : J → V → ℂ}
    {B : Set V} (h : ∀ i ∈ u, DifferentiableOn ℂ (f i) B) : DifferentiableOn ℂ (fun b => ∏ i ∈ u, f i b) B := by sorry
