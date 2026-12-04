-- Prove2me | Theorems.hex_4e.hex_a7.Thm_GlobalTheory_Published_ComplexSeries_exists_unit
-- name    : GlobalTheory.Published.ComplexSeries.exists_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:48:16.573419+00:00
-- url     : https://prove2.me/theorems/4ea7f103-4c8b-5d12-b78e-d097eb7d7e45
-- title:
--   Complex Series: exists unit
-- statement:
--   The Complex Series construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIsotropicFlagLinesUnitaryTwoTwo.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIsotropicFlagLinesUnitaryTwoTwo.lean#L46-L64

import Mathlib
import Definitions.hex_15.hex_c4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ComplexPrincipalSeriesIrreducible
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Definitions.hex_da.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIsotropicFlagLinesUnitaryTwoTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.RealInd
open GlobalTheory.LeviFactor GlobalTheory.LeviFactor.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ComplexSeries
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}

theorem GlobalTheory.Published.ComplexSeries.exists_unit {b : ℕ} {W' : Flag n b} (hW' : IsIsoFlag ε (fun _ => 1) W') (S : Subgroup (UJ ε)) (s : Fin b → ℂ)
    (μ : Measure ↥(KG ε ⊓ S)) [IsProbabilityMeasure μ] {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {ρ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)}
    {ι : indFun S (fun _ => 1) W' (fun _ => (1 : ℂ →L[ℂ] ℂ)) s →ₗ[ℂ] X}
    (h : IsIndModel S (KG ε ⊓ S) μ _ ρ ι) : ∃ w : X, ‖w‖ = 1 := by sorry
