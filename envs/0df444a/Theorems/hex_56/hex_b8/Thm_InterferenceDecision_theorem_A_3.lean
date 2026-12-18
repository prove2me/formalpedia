-- Prove2me | Theorems.hex_56.hex_b8.Thm_InterferenceDecision_theorem_A_3
-- name    : InterferenceDecision.theorem_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:58.629707+00:00
-- url     : https://prove2.me/theorems/56b8d84d-14a6-524b-b86b-7c14064a2bc8
-- title:
--   Theorem A.3 — Markov-chain A/A experiment: √N·ĜTE_N ⇒ N(0,(1/a+1/(1−a))V), N·V̂ar_N →p (1/a+1/(1−a))V, and T̂_N ⇒ N(0,1) (corrected: the t-statistic clause needs V > 0)
-- statement:
--   In an A/A experiment of Markov chains ($P$ irreducible on a finite set, reward $g$, arbitrary initial distribution), suppose $0<a<1$, and let $V=\sum_x\varphi(x)(g(x)-\sum_{x'}\varphi(x')g(x'))^2$ (34). Then $\sqrt N\,\widehat{GTE}_N\Rightarrow N(0,(1/a+1/(1-a))V)$ (35), $N\,\widehat{Var}_N\to_p(1/a+1/(1-a))V$ (36), and, if $V>0$, $\widehat{GTE}_N/\sqrt{\widehat{Var}_N}\Rightarrow N(0,1)$.
--
--   Differences from the source:
--   - encoding: an A/A experiment of Markov chains: P(·,·|0) = P(·,·|1) = P irreducible, g(x,0) = g(x,1) = g(x) → MarkovAB.ofAA P g with P stochastic and irreducible on a nonempty finite S; reason: Appendix A.2, p. 50
--   - encoding: the chain X_1, X_2, … with i.i.d. Bernoulli(a) assignments (Appendix A.1) → the law of (X_i, Z_i)_{i≤N}: μ(x_1) Π a^{Z_i}(1−a)^{1−Z_i} Π P(x_i, x_{i+1}|Z_i); reason: same finite-dimensional laws; every statistic is a function of (X_i, Z_i)_{i≤N}
--   - reading: "regardless of the initial distribution" → every probability vector μ on S; reason: as printed
--   - encoding: ĜTE_N, V̂ar_N, T̂_N undefined when N_1 ≤ 1 or N_0 ≤ 1 (p. 12) → value 0 there (Lean's x/0 = 0); reason: the event has probability a^N + (1−a)^N + N(a(1−a)^{N−1} + a^{N−1}(1−a)) → 0, so no limit changes
--   - encoding: ⇒ and →p as N → ∞; N(0, v) → ConvInLaw (E_N[h(f_N)] → ∫ h dN(0,v) for every bounded continuous h) and ConvInProb (P_N(|f_N − c| > ε) → 0 for every ε > 0) over the finite law of the first N observations; N(0, v) = gaussianReal 0 v; reason: the definitions of convergence in distribution and in probability; N(0,0) is the Dirac mass
--   - correction: ĜTE_N/√V̂ar_N ⇒ N(0,1) (no condition) → only when V > 0 (g not constant); reason: if g is constant, ĜTE_N = 0 and V̂ar_N = 0, the statistic is 0/0 (0 in Lean) and cannot converge to N(0,1). Excluded: constant rewards (V = 0, since φ > 0 by irreducibility); clauses (35)-(36) keep V = 0
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Theorem A.3, p. 51

import Mathlib
import Definitions.hex_99.hex_a6.Def_InterferenceDecision_MarkovAB

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Theorem A.3** (arXiv:2410.06580v4, Theorem A.3, p. 51; corrected). Suppose `0 < a < 1`. For an
A/A experiment (`P(·,·|0) = P(·,·|1) = P` irreducible, `g(x, 0) = g(x, 1) = g(x)`, arbitrary initial
distribution `μ`): `√N ĜTE_N ⇒ N(0, (1/a + 1/(1−a)) V)` (35) with `V` of (34);
`N V̂ar_N →p (1/a + 1/(1−a)) V` (36); and, when `V > 0` (`g` not constant), the t-test statistic
`ĜTE_N / √V̂ar_N ⇒ N(0, 1)` (printed without `V > 0`). -/
theorem theorem_A_3 {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ) (g : S → ℝ)
    (hP : IsStochastic P) (hirr : IsIrreducible P) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (μ : S → ℝ) (hμ : IsProbVec μ) :
    ConvInLaw (Ω := fun N => MarkovAB.Outcome S N) (fun N => (MarkovAB.ofAA P g).trajWeight a μ N)
      (fun N ω => Real.sqrt N * (MarkovAB.ofAA P g).gte ω)
      (gaussianReal 0 ((1 / a + 1 / (1 - a)) * aaMarkovV P g).toNNReal) ∧
    ConvInProb (Ω := fun N => MarkovAB.Outcome S N) (fun N => (MarkovAB.ofAA P g).trajWeight a μ N)
      (fun N ω => (N : ℝ) * (MarkovAB.ofAA P g).var ω) ((1 / a + 1 / (1 - a)) * aaMarkovV P g) ∧
    (0 < aaMarkovV P g →
      ConvInLaw (Ω := fun N => MarkovAB.Outcome S N)
        (fun N => (MarkovAB.ofAA P g).trajWeight a μ N)
        (fun _ ω => (MarkovAB.ofAA P g).tstat ω) (gaussianReal 0 1)) := by sorry

end InterferenceDecision
