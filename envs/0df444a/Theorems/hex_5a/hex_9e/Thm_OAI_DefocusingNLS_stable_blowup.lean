-- Prove2me | Theorems.hex_5a.hex_9e.Thm_OAI_DefocusingNLS_stable_blowup
-- name    : OAI.DefocusingNLS.stable_blowup
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T22:26:08.945176+00:00
-- url     : https://prove2.me/theorems/5a9edf79-3a10-5ddc-91dd-f20184472740
-- title:
--   Theorem 1.1 — An open set of blowup data
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1** (An open set of blowup data). There exist an odd integer $p \ge 3$, a finite integer $k > 8$, and a nonempty open set $\mathcal U \subset H^k(\mathbb T^{12}; \mathbb C)$ with the following property. For every $u_0 \in \mathcal U$, the unique local solution of (1.1) extends to $$u \in C([0,T); H^k) \cap C^1([0,T); H^{k-2})$$ for some finite $T > 0$, but has no continuous $H^k$ extension through $T$. More precisely, there are $x_* \in \mathbb T^{12}$ and $c_0 > 0$ such that $$\lim_{t \uparrow T} (T-t)^{1/(p-1)} |u(t, x_*)| = c_0.$$ The power can be chosen sufficiently large, and $k$ is then fixed after that choice.”
--
--   Equation (1.1), on p. 1, is $i\partial_t u + \Delta u = |u|^{p-1}u$ on $\mathbb T^d = (\mathbb R/2\pi\mathbb Z)^d$.
--
--   The statement: for every natural number $p_0$ there are natural numbers $p$ and $k$ with $p_0 \le p$, $p$ odd, $p \ge 3$ and $k > 8$, and a nonempty open set $U$ of `FourierL2`, such that every $f \in U$ satisfies two predicates of the bundle `Def_DefocusingNLSTorus`, both with $m = (p-1)/2$:
--
--   - `IsClassicalDefocusingFlow`: the flow $u$ of $f$ starts at $f$, is continuous on its maximal domain $D$, becomes continuously differentiable on $D$ after the smoothing multiplier $(1+|n|^2)^{-1}$, and satisfies the equation in that smoothed form at every $t \in D$;
--   - `HasFiniteTimeSelfSimilarBlowup` with exponent $1/(p-1)$: there are $T > 0$, a point $x$ of the torus and $c > 0$ with $[0,T) \subseteq D$, $D$ bounded above with supremum $T$, $(T-t)^{1/(p-1)}\,|u(t,x)| \to c$ as $t \uparrow T$, and $u$ not continuous at $T$ from the left.
--
--   Here an element $f$ of `FourierL2` (square-summable coefficients on $\mathbb Z^{12}$) stands for the function with Fourier coefficients $(1+|n|^2)^{-k/2} f_n$, so that the $\ell^2$ norm of $f$ is the $H^k$ norm used.
--
--   *Formalization note.* The space $H^k$ is written in the weighted coefficients above, and the equation of `IsClassicalDefocusingFlow` is the one obtained by applying the multiplier $(1+|n|^2)^{-1}$ to (1.1). The Lean does not assert that the solution is unique. Its solution is the one defined in the bundle: the maximal domain $D$ is the union of the time intervals around $0$ on which the equation in interaction form has a differentiable solution in $\ell^2$ with datum $f$, and at each $t \in D$ the value is taken from one such solution by an arbitrary choice. The conditions of `IsClassicalDefocusingFlow` are required on all of $D$, which contains negative times as well as $[0,T)$. The clause “no continuous $H^k$ extension through $T$” is written as failure of left continuity at $T$ of the flow, whose value at a time outside $D$, such as $T$, is $0$ by definition: literally it says that $u(t)$ does not tend to $0$ in $\ell^2$ as $t \uparrow T$. The word “self-similar” in the predicate's name refers to the pointwise rate alone; no profile or rescaling is asserted. The quantifier “for every $p_0$” expresses the sentence “The power can be chosen sufficiently large”: it gives admissible odd powers beyond any bound, not every large odd power.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release preprint, September 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf, p. 1, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DefocusingNLS.lean (result family 371), Apache License 2.0

import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate ContDiff

attribute [local instance 2000] instPolynormableSpace
  TopologicalSpace.PseudoMetrizableSpace.regularSpace

namespace OAI.DefocusingNLS

attribute [local irreducible] HasFiniteTimeSelfSimilarBlowup IsClassicalDefocusingFlow
  maximalSobolevInteractionDomain

theorem stable_blowup (p₀ : ℕ) :
    ∃ p k : ℕ, p₀ ≤ p ∧ Odd p ∧ 3 ≤ p ∧ ∃ hk : 8 < (k : ℝ),
      ∃ U : Set FourierL2, U.Nonempty ∧ IsOpen U ∧ ∀ f ∈ U,
        IsClassicalDefocusingFlow k (by linarith) ((p - 1) / 2) f ∧
        HasFiniteTimeSelfSimilarBlowup k (by linarith) ((p - 1) / 2)
          (1 / ((p : ℝ) - 1)) f := by
  sorry

end OAI.DefocusingNLS
