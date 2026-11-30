-- Prove2me | Theorems.hex_4f.hex_ea.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_point
-- name    : PositivityTheory.Xgp.c_bm_exists_bounds.point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:09:30.835882+00:00
-- url     : https://prove2.me/theorems/4fea16d1-0390-5dd0-b4a0-2ade14ae0352
-- title:
--   c bm exists bounds: point
-- statement:
--   The c bm exists bounds construction uses the point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCBmExistsBounds.lean#L281-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCBmExistsBounds.lean#L281-L400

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

theorem PositivityTheory.Xgp.c_bm_exists_bounds.point (p q : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ C₀ : ℝ, ∀ (r : ℝ), Real.exp 1 ≤ r →
    ∀ (Γ : V → Matrix (Fin (p + q)) (Fin (p + q)) ℂ) (w : V), (Γ w).PosDef →
    ((Γ w)⁻¹ - (c : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ)).PosSemidef →
    (((C * r : ℝ) : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) - (Γ w)⁻¹).PosSemidef →
    (∀ a b, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w' => Γ w' a b) w ∧
      ‖fderiv ℝ (fun w' => Γ w' a b) w‖ ≤ C * Real.exp (r / 2)) →
    (∀ a b, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w' => blockG (Γ w') a b) w) ∧ ∀ C', C₀ ≤ C' →
      ((((r ^ C' : ℝ) : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) - blockG (Γ w)).PosSemidef ∧
      (((r ^ C' : ℝ) : ℂ) • blockG (Γ w) - 1).PosSemidef) ∧
      ∀ a b, ‖fderiv ℝ (fun w' => blockG (Γ w') a b) w‖ ≤ C' * r ^ C' * Real.exp (r / 2) := by sorry
