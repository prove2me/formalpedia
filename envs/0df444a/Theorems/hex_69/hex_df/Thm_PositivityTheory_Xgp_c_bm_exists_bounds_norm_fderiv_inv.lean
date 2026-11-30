-- Prove2me | Theorems.hex_69.hex_df.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_norm_fderiv_inv
-- name    : PositivityTheory.Xgp.c_bm_exists_bounds.norm_fderiv_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:09:28.826299+00:00
-- url     : https://prove2.me/theorems/69dfdfc4-f57d-5a2e-b491-96c32d4982e5
-- title:
--   c bm exists bounds: norm fderiv inv
-- statement:
--   The c bm exists bounds construction uses the norm fderiv inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCBmExistsBounds.lean#L200-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCBmExistsBounds.lean#L200-L244

import Mathlib
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_73.hex_ff.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_bounds
set_option linter.unusedSectionVars false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : Type} [Fintype m] [DecidableEq m]

theorem PositivityTheory.Xgp.c_bm_exists_bounds.norm_fderiv_inv {A : V → Matrix m m ℂ} {w : V}
    (h : ∀ a b, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w' => A w' a b) w) (hd : (A w).det ≠ 0) {β δ : ℝ}
    (hβ : ∀ a b, ‖(A w)⁻¹ a b‖ ≤ β) (hδ : ∀ a b, ‖fderiv ℝ (fun w' => A w' a b) w‖ ≤ δ) (a b : m) :
    ‖fderiv ℝ (fun w' => (A w')⁻¹ a b) w‖ ≤ (Fintype.card m) ^ 2 * (β ^ 2 * δ) := by sorry
