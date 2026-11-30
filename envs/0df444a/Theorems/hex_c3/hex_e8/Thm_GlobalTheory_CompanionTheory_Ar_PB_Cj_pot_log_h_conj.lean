-- Prove2me | Theorems.hex_c3.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_pot_log_h_conj
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Cj.pot_log_h_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:17:16.835879+00:00
-- url     : https://prove2.me/theorems/c3e8b5ad-9b66-4c06-9e06-12f152d05611
-- title:
--   Cj: pot log h conj
-- statement:
--   The Cj construction uses the pot log h conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LiftSystemRealStructure.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LiftSystemRealStructure.lean#L65-L75

import Mathlib
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_4b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullbackStatement
import Definitions.hex_1d.hex_66.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftSystemRealStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj

theorem GlobalTheory.CompanionTheory.Ar.PB.Cj.pot_log_h_conj {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (f : HermLine ι)
    (hf : IsConjInvariantH f) {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) {a : K → ℂ}
    (ha : ∀ k, a k ≠ 0) :
    Real.log (f.h (fun p => a p.1 * cj z p)) - Real.log (f.h z) =
      ∑ k, (f.a k : ℝ) * Real.log ‖a k‖ := by sorry
