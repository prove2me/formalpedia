-- Prove2me | Theorems.hex_91.hex_a5.Thm_GlobalTheory_ProjVar_jac_coord
-- name    : GlobalTheory.ProjVar.jac_coord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:25:13.75054+00:00
-- url     : https://prove2.me/theorems/91a50541-9e31-5837-a58b-ded1513bb888
-- title:
--   Proj Var: jac coord
-- statement:
--   The Proj Var construction uses the jac coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemEqnSetOmegaCoeff.lean#L743-L751
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemEqnSetOmegaCoeff.lean#L743-L751

import Mathlib
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V leviV)
open MeasureTheory
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped ContDiff
open GlobalTheory GlobalTheory.ProjVar
open Var
variable (F : Type) [Field F] (σ : F →+* ℂ) (n : ℕ)

theorem GlobalTheory.ProjVar.jac_coord {Y : Var F} (c : AlgChart Y.str σ Y.dim) {y : Y.pts σ} (hy : y ∈ c.e.source)
    (h : genericPoint Y.X ∈ c.U) : Var.jac c 1 (fun i => Y.cx σ (fnOf c.U h (c.x i))) y = 1 := by sorry
