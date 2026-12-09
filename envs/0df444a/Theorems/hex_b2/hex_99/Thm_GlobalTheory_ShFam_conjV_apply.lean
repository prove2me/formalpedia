-- Prove2me | Theorems.hex_b2.hex_99.Thm_GlobalTheory_ShFam_conjV_apply
-- name    : GlobalTheory.ShFam.conjV_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:06:57.565457+00:00
-- url     : https://prove2.me/theorems/b2990536-83b1-5436-9e1c-2ac557ceef47
-- title:
--   Sh Fam: conj V apply
-- statement:
--   The Sh Fam construction uses the conj V apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConjSmoothOnPreimageCharts.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConjSmoothOnPreimageCharts.lean#L22-L22

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_f4.hex_90.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_DifferentiableAtChart
import Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmoothOnPreimageCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open ReciprocityTheory.L2DbarEstimates (V bas wd wdb leviV)
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ShFam
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.ShFam.conjV_apply (n : ℕ) (v : V n) (a : Fin n) : conjV n v a = starRingEnd ℂ (v a) := by sorry
