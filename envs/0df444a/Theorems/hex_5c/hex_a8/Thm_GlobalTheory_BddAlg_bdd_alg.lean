-- Prove2me | Theorems.hex_5c.hex_a8.Thm_GlobalTheory_BddAlg_bdd_alg
-- name    : GlobalTheory.BddAlg.bdd_alg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:20.696993+00:00
-- url     : https://prove2.me/theorems/5ca87074-fcfe-4d00-964e-f52855146419
-- title:
--   Bdd Alg: bdd alg
-- statement:
--   The Bdd Alg construction uses the bdd alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L301-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L301-L375

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}

theorem GlobalTheory.BddAlg.bdd_alg : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (σ : Type), (∀ S T : MvPowerSeries σ K, _root_.GlobalTheory.ConvSer.Intg S → _root_.GlobalTheory.ConvSer.Intg T → _root_.GlobalTheory.ConvSer.Intg (S + T) ∧ _root_.GlobalTheory.ConvSer.Intg (S - T) ∧ _root_.GlobalTheory.ConvSer.Intg (S * T)) ∧ (∀ S T : MvPowerSeries σ K, _root_.GlobalTheory.ConvSer.Bdd S → _root_.GlobalTheory.ConvSer.Bdd T → _root_.GlobalTheory.ConvSer.Bdd (S + T) ∧ _root_.GlobalTheory.ConvSer.Bdd (S - T) ∧ _root_.GlobalTheory.ConvSer.Bdd (S * T)) ∧ (∀ (S : MvPowerSeries σ K) (n : ℕ), (_root_.GlobalTheory.ConvSer.Intg S → _root_.GlobalTheory.ConvSer.Intg (S ^ n)) ∧ (_root_.GlobalTheory.ConvSer.Bdd S → _root_.GlobalTheory.ConvSer.Bdd (S ^ n)) ∧ (_root_.GlobalTheory.ConvSer.Intg S → _root_.GlobalTheory.ConvSer.Bdd S)) ∧ (∀ a : K, _root_.GlobalTheory.ConvSer.Bdd (MvPowerSeries.C a : MvPowerSeries σ K) ∧ (‖a‖ ≤ 1 → _root_.GlobalTheory.ConvSer.Intg (MvPowerSeries.C a : MvPowerSeries σ K)) ∧ (‖a‖ < 1 → _root_.GlobalTheory.ConvSer.Small (MvPowerSeries.C a : MvPowerSeries σ K))) ∧ (∀ i : σ, _root_.GlobalTheory.ConvSer.Small (MvPowerSeries.X i : MvPowerSeries σ K)) ∧ (∀ (ι : Type) (t : Finset ι) (f : ι → MvPowerSeries σ K), ((∀ i ∈ t, _root_.GlobalTheory.ConvSer.Intg (f i)) → _root_.GlobalTheory.ConvSer.Intg (∏ i ∈ t, f i) ∧ _root_.GlobalTheory.ConvSer.Intg (∑ i ∈ t, f i)) ∧ ((∀ i ∈ t, _root_.GlobalTheory.ConvSer.Bdd (f i)) → _root_.GlobalTheory.ConvSer.Bdd (∏ i ∈ t, f i) ∧ _root_.GlobalTheory.ConvSer.Bdd (∑ i ∈ t, f i))) ∧ (∀ (ρ : Type) [Fintype ρ] (a : ρ → MvPowerSeries σ K) (S : MvPowerSeries ρ K), (∀ j, _root_.GlobalTheory.ConvSer.Intg (a j)) → (∀ j, MvPowerSeries.constantCoeff (a j) = 0) → (_root_.GlobalTheory.ConvSer.Intg S → _root_.GlobalTheory.ConvSer.Intg (MvPowerSeries.subst a S)) ∧ (_root_.GlobalTheory.ConvSer.Bdd S → _root_.GlobalTheory.ConvSer.Bdd (MvPowerSeries.subst a S))) ∧ (∀ (a : MvPowerSeries σ K) (f : PowerSeries K), _root_.GlobalTheory.ConvSer.Intg a → MvPowerSeries.constantCoeff a = 0 → (_root_.GlobalTheory.ConvSer.Intg f → _root_.GlobalTheory.ConvSer.Intg (f.subst a)) ∧ (_root_.GlobalTheory.ConvSer.Bdd f → _root_.GlobalTheory.ConvSer.Bdd (f.subst a))) ∧ (∀ (k ι : Type) [CommRing k] (φ : k →+* K) (a : ι → MvPowerSeries σ K) (A : MvPolynomial ι k), (∀ j, _root_.GlobalTheory.ConvSer.Bdd (a j)) → _root_.GlobalTheory.ConvSer.Bdd (MvPolynomial.eval₂ ((MvPowerSeries.C : K →+* MvPowerSeries σ K).comp φ) a A)) ∧ (∀ f : PowerSeries K, (_root_.GlobalTheory.ConvSer.Intg f ↔ ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) ∧ (_root_.GlobalTheory.ConvSer.Bdd f ↔ ∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n f‖ ≤ C)) := by sorry
