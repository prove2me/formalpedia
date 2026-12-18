-- Prove2me | Theorems.hex_a9.hex_b6.Thm_CalibMechDesign_firstRecordContinuationPayoff
-- name    : CalibMechDesign.firstRecordContinuationPayoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:06:53.807749+00:00
-- url     : https://prove2.me/theorems/a9b6811e-bb1d-51a0-b807-b1907bb42efb
-- title:
--   Average payoff after conditioning on the first record
-- statement:
--   Suppose the joint masses of a finite dynamic mechanism factor at the first record $r$ into a weight $c_r$ and a continuation play law $P_r$. For every payoff function,
--   $$\lim_{T\to\infty}\left(E[U_{T+1}]-\sum_r c_r E_r[U_T]\right)=0.$$
--
--   This permits a public disclosure at the first date to select among continuation mechanisms.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.2, public disclosure construction in Steps 2–3, pp. 59–60, and Appendix D.3.1, finite-horizon recursion.

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Filter Topology

theorem CalibMechDesign.firstRecordContinuationPayoff {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (ψ : DynMech S M A) (hψ : ψ.IsMarkov) (σ : AgentStrategy Θ M A) (hσ : σ.IsValid)
    (ρ' : Rec Θ M A → Measure S) (hρ : ∀ r, IsProbabilityMeasure (ρ' r))
    (φ : Rec Θ M A → DynMech S M A) (hφ : ∀ r, (φ r).IsMarkov)
    (σ' : Rec Θ M A → AgentStrategy Θ M A) (hs : ∀ r, (σ' r).IsValid)
    (c : Rec Θ M A → ℝ) (hc : ∀ r, 0 ≤ c r)
    (hpoint : ∀ (r : Rec Θ M A) (t : ℕ) (s : S) (h : Fin t → Rec Θ M A),
      playLaw ρ f a0 ψ σ (t+1) {(s,Fin.cons r h)} = ENNReal.ofReal (c r) * playLaw (ρ' r) f a0 (φ r) (σ' r) t {(s,h)})
    (u : A → Θ → S → ℝ) :
    Tendsto (fun T => avgPayoff ρ f a0 u ψ σ (T+1) - ∑ r, c r * avgPayoff (ρ' r) f a0 u (φ r) (σ' r) T) atTop (𝓝 0) := by sorry
