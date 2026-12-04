-- Prove2me | Theorems.hex_be.hex_e9.Thm_GlobalTheory_ProjVar_Var_IsCurve_deg_nonneg_of_eff
-- name    : GlobalTheory.ProjVar.Var.IsCurve.deg_nonneg_of_eff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:04:02.575816+00:00
-- url     : https://prove2.me/theorems/bee93eec-01a9-5f03-9c08-cd2a22fffa91
-- title:
--   Is Curve: deg nonneg of eff
-- statement:
--   The Is Curve construction uses the deg nonneg of eff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L353-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L353-L357

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
variable {Y}
open GlobalTheory.ProjVar.Var.IsCurve
variable {C : Y.Cl} (hC : Y.IsCurve C)
include hC

theorem GlobalTheory.ProjVar.Var.IsCurve.deg_nonneg_of_eff {Δ : Y.Dv} (h : Y.Eff Δ) (hs : ¬ Y.subCl C (Y.supp Δ)) :
    0 ≤ Y.deg C Δ ∧ ((∃ y ∈ C, y ∈ Y.supp Δ) → 0 < Y.deg C Δ) := by sorry
