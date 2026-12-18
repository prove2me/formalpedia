-- Prove2me | Theorems.hex_bc.hex_6e.Thm_CalibMechDesign_deviationAfterPrefix
-- name    : CalibMechDesign.deviationAfterPrefix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:22:43.863391+00:00
-- url     : https://prove2.me/theorems/bc6e9395-4fa2-5598-aed9-53c2787df6dc
-- title:
--   Payoff gains from exit and undetectable reporting after a history
-- statement:
--   Fix a public type-allocation prefix $h$ in a finite dynamic direct mechanism. The agent participates and reports truthfully until that prefix is observed. She may then exit permanently, or use a stationary undetectable reporting rule $\sigma$. For each choice there is a valid behavioral strategy for which
--   $$E[U_T^{\rm dev}]-E[U_T^{\rm truth}]-\sum_{s,j,a} X_h^T(s,j,a)\,[v^{\rm dev}(a,j,s)-u(a,j,s)]\longrightarrow0.$$
--   Here $X_h^T$ is truthful occupation marked by $h$. The comparison payoff is the outside utility after exit and the expected utility conditional on the reported type under $\sigma$ otherwise. Without a prefix restriction, the truthful-law occupation pairing agrees asymptotically with the expected truthful average for every test payoff.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.1, proof of necessity of Theorem 4, ex ante participation and undetectable deviations after observing history, (C.29)–(C.32), pp. 52–54.

import Definitions.hex_0e.hex_d0.Def_CalibMechDesign_PrefixOccupation
open CalibMechDesign.PrefixOccupation
open CalibMechDesign CalibMechDesign.PlayTable MeasureTheory ProbabilityTheory Finset Filter Topology Classical
open scoped ENNReal

theorem CalibMechDesign.deviationAfterPrefix {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Belief Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (u : A → Θ → Ω → ℝ) (φ : DynMech Ω Θ A) (hφ : φ.IsMarkov) :
    let P := mass p.val f (chance φ a0)
    (∀ g : A → Θ → Ω → ℝ, Tendsto (fun T => test P (Fin.elim0 : Word Θ A 0) T g -
      avgPayoff (priorMeasure p.val) f a0 g φ truthful T) atTop (𝓝 0)) ∧
    ∀ k (h : Word Θ A k) (quit : Prop) (σ : Θ → Θ → ℝ), IsUndetectable f σ →
      ∃ st : AgentStrategy Θ Θ A, st.IsValid ∧ Tendsto (fun T =>
        test P h T (fun a t s => (if quit then u a0 t s else reversePay f u σ a t s) - u a t s) -
        (avgPayoff (priorMeasure p.val) f a0 u φ st T - avgPayoff (priorMeasure p.val) f a0 u φ truthful T))
        atTop (𝓝 0) := by sorry
