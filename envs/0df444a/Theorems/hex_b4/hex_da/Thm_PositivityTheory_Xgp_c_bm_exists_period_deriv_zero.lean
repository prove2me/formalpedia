-- Prove2me | Theorems.hex_b4.hex_da.Thm_PositivityTheory_Xgp_c_bm_exists_period_deriv_zero
-- name    : PositivityTheory.Xgp.c_bm_exists_period.deriv_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:48:59.406209+00:00
-- url     : https://prove2.me/theorems/b4dab587-0381-4427-b616-dac31cd37c9f
-- title:
--   c bm exists period: deriv zero
-- statement:
--   The c bm exists period construction uses the deriv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/DerivZero.lean#L45-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/DerivZero.lean#L45-L218

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_d7.hex_a3.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodOfFrames
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HolDifferentiableAt
import Definitions.hex_79.hex_b3.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_DerivZero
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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
open GlobalTheory.PeriodChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {g : ℕ}

theorem PositivityTheory.Xgp.c_bm_exists_period.deriv_zero {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {ty : Fin g → (E →+* ℂ)}
    (FU : FamilyUnif Xo σ ty) (i : Fin FU.n) {n : ℕ} {B : Set (Fin n → ℂ)} (hB : IsOpen B) (h0 : 0 ∈ B)
    {P : (Fin n → ℂ) → ((FU.Di i).La →+ (Fin g → ℂ))} (hP : IsHolPeriods (FU.Di i) ty B P) (v : Fin n → ℂ) :
    ∃ α β : Matrix (Fin g) (Fin g) ℂ,
      (∀ x, fderiv ℂ (fun u => P u x) 0 v = α *ᵥ P 0 x + β *ᵥ star (P 0 x)) ∧
      (∀ i k, ty i ≠ ty k → α i k = 0) ∧ (∀ i k, ty i ≠ ComplexEmbedding.conjugate (ty k) → β i k = 0) ∧
      ((∀ i k, ty i (H.rt : E) = H.rt0 → β i k = 0) → ∀ (U : Xo.X.Opens) (f : Γ(Xo.X, U)),
        ⊤ ≤ FU.u i (P 0) ⁻¹ᵁ U → fderiv ℂ (fun u => valAt' (FU.u i (P u)) U f) 0 v = 0) := by sorry
