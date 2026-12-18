-- Prove2me | Theorems.hex_49.hex_31.Thm_InterferenceDecision_theorem_A_1
-- name    : InterferenceDecision.theorem_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:00.852618+00:00
-- url     : https://prove2.me/theorems/4931f8a4-5bdd-58f9-be0e-b2fe194d8a73
-- title:
--   Theorem A.1 — CLT for the difference-in-means estimator in a Markov-chain A/B experiment (corrected: σ̃²_a ≥ 0; Cesàro reading of (31))
-- statement:
--   In an A/B experiment on a finite Markov chain (Appendix A.1; $P(\cdot,\cdot|0)$, $P(\cdot,\cdot|1)$ irreducible), suppose $0<a<1$. Then, regardless of the initial distribution, $\widehat{GTE}_N\to_pADE_a$, and
--   $$\sqrt N(\widehat{GTE}_N-ADE_a)\Rightarrow N(0,\tilde\sigma_a^2),\qquad \tilde\sigma_a^2=\frac{V(0)}{1-a}+\frac{V(1)}a+2\sum_{j>1}\big[C_j(0,0)+C_j(1,1)-C_j(0,1)-C_j(1,0)\big],$$
--   where the series has a Cesàro sum (the limit of the averages of its partial sums), which is its value, and $\tilde\sigma_a^2\ge0$.
--
--   Differences from the source:
--   - encoding: finite state space S, P(·,·|z) irreducible → S a nonempty Fintype; IsStochastic and IsIrreducible (∀ x x', ∃ n, Pⁿ(x,x') > 0) for P(·,·|0), P(·,·|1); φ_a, φ_z the unique invariant distributions; reason: the standing assumptions of Appendix A.1; nonemptiness is implicit in a state space carrying a chain
--   - encoding: the chain X_1, X_2, … with i.i.d. Bernoulli(a) assignments (Appendix A.1) → the law of (X_i, Z_i)_{i≤N}: μ(x_1) Π a^{Z_i}(1−a)^{1−Z_i} Π P(x_i, x_{i+1}|Z_i); reason: same finite-dimensional laws; every statistic is a function of (X_i, Z_i)_{i≤N}
--   - reading: "regardless of the initial distribution" → every probability vector μ on S; reason: as printed
--   - encoding: ĜTE_N, V̂ar_N, T̂_N undefined when N_1 ≤ 1 or N_0 ≤ 1 (p. 12) → value 0 there (Lean's x/0 = 0); reason: the event has probability a^N + (1−a)^N + N(a(1−a)^{N−1} + a^{N−1}(1−a)) → 0, so no limit changes
--   - encoding: ⇒ and →p as N → ∞; N(0, v) → ConvInLaw (E_N[h(f_N)] → ∫ h dN(0,v) for every bounded continuous h) and ConvInProb (P_N(|f_N − c| > ε) → 0 for every ε > 0) over the finite law of the first N observations; N(0, v) = gaussianReal 0 v; reason: the definitions of convergence in distribution and in probability; N(0,0) is the Dirac mass
--   - encoding: C_j(z,z') = E_{ν_a}[(g(X_1,z) − m_z)(g(X_j,z') − m_{z'}) | Z_1 = z, Z_j = z'] → Σ_{x,x'} φ_a(x)(g(x,z) − m_z)(P_z P_a^{j−2})(x,x')(g(x',z') − m_{z'}); reason: the Markov property: given X_1 = x, Z_1 = z, X_j has law (P_z P_a^{j−2})(x,·) and is independent of Z_j
--   - reading: Σ_{j>1} [C_j(0,0) + C_j(1,1) − C_j(0,1) − C_j(1,0)] in (31) → its Cesàro sum, asserted to exist (HasCesaroSum); reason: for periodic P(·,·|a) the terms need not tend to 0 (S = {0,1}, both P_z the swap, g(x,0) = x, g(x,1) = 0, a = 1/2: C_j(0,0) = (−1)^{j−1}/4, other C_j = 0), so the ordinary series diverges; the Cesàro sum exists for every finite irreducible chain and equals the ordinary sum when that converges
--   - correction: σ̃²_a > 0 → σ̃²_a ≥ 0; reason: false for a constant reward: S = {s} (or g ≡ 0) gives V(0) = V(1) = C_j = 0, so σ̃²_a = 0, and √N(ĜTE_N − ADE_a) = 0 converges to the Dirac law N(0,0). Excluded: nothing from the CLT; only the strict sign is weakened, and no positivity criterion is given by the source
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Theorem A.1, p. 46

import Mathlib
import Definitions.hex_99.hex_a6.Def_InterferenceDecision_MarkovAB

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Theorem A.1** (arXiv:2410.06580v4, Theorem A.1, p. 46; corrected). Suppose `0 < a < 1`. Then
regardless of the initial distribution `μ`, `ĜTE_N →p ADE_a`, and
`√N (ĜTE_N − ADE_a) ⇒ N(0, σ̃²_a)` (30), where
`σ̃²_a = V(0)/(1−a) + V(1)/a + 2 ∑_{j>1} [C_j(0,0) + C_j(1,1) − C_j(0,1) − C_j(1,0)]` (31), the series
read as its Cesàro sum (which exists), and `σ̃²_a ≥ 0` (printed `> 0`, false for a constant reward). -/
theorem theorem_A_1 {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (hE : E.Valid) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (μ : S → ℝ) (hμ : IsProbVec μ) :
    ConvInProb (Ω := fun N => MarkovAB.Outcome S N) (fun N => E.trajWeight a μ N)
      (fun _ ω => E.gte ω) (E.ADE a) ∧
    HasCesaroSum (fun j => E.covTerm a (j + 2)) (cesaroSum (fun j => E.covTerm a (j + 2))) ∧
    ConvInLaw (Ω := fun N => MarkovAB.Outcome S N) (fun N => E.trajWeight a μ N)
      (fun N ω => Real.sqrt N * (E.gte ω - E.ADE a)) (gaussianReal 0 (E.sigmaTildeSq a).toNNReal) ∧
    0 ≤ E.sigmaTildeSq a := by sorry

end InterferenceDecision
