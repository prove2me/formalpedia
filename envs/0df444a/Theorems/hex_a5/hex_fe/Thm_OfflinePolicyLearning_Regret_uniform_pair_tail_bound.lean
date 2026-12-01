-- Prove2me | Theorems.hex_a5.hex_fe.Thm_OfflinePolicyLearning_Regret_uniform_pair_tail_bound
-- name    : OfflinePolicyLearning.Regret.uniform_pair_tail_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:00:48.552274+00:00
-- url     : https://prove2.me/theorems/a5fe952b-b83c-567a-8be8-5b98ff4673b2
-- title:
--   Uniform tail bound for policy-pair-indexed empirical processes: $P(\sup_{\pi_a,\pi_b}|\sum_i(\varphi-\mathbb E\varphi)|\ge c)\le C\sqrt{m\,\mathbb E\beta^2}/c$
-- statement:
--   Uniform tail bound for empirical processes indexed by pairs of policies (a non-explicit-constant, variance-adaptive form of the uniform concentration used in Theorem 2 and Lemma 2).
--
--   Let $\Pi$ be a nonempty class of measurable policies $\pi:\mathcal X\to\{1,\dots,d\}$ that is permissible (for every $m$ and every action pattern $s$, the set of point sequences $(x_1,\dots,x_m)$ on which some $\pi\in\Pi$ realizes $s$ is measurable) and whose entropy integral is finite, $\kappa(\Pi)=\int_0^1\sqrt{\log N_H(\varepsilon^2,\Pi)}\,d\varepsilon<\infty$.
--
--   Then there is a constant $C\ge 0$, depending only on $\Pi$, with the following property. Let $\nu$ be a probability law on a measurable space $\mathcal W$, let $\chi:\mathcal W\to\mathcal X$ be measurable, and let $\varphi:\mathcal W\times[d]^2\to\mathbb R$ be measurable in its first argument, vanish on the diagonal ($\varphi(w,(l,l))=0$) and be dominated by a measurable, $\nu$-integrable envelope $\beta$: $|\varphi(w,l)|\le\beta(w)$. Let $Z_1,\dots,Z_m$ be iid with law $\nu$ (indexed by any finite set of size $m$). Then for every $c\in(0,\infty)$,
--   $$
--   \mathbb P\Big(\sup_{\pi_a,\pi_b\in\Pi}\Big|\sum_{i=1}^m\Big(\varphi\big(Z_i,(\pi_a(\chi Z_i),\pi_b(\chi Z_i))\big)-\mathbb E_\nu\,\varphi\big(W,(\pi_a(\chi W),\pi_b(\chi W))\big)\Big)\Big|\ge c\Big)\le \frac{C\sqrt{m\,\mathbb E_\nu[\beta^2]}}{c}.
--   $$
--
--   The bound scales with the $L^2(\nu)$ size of the envelope, not with its sup norm. Applied to oracle AIPW score differences it gives the $O_p(n^{-1/2})$ uniform concentration of $\tilde\Delta-\Delta$; applied fold by fold to the cross-fitting error terms $S_1^j,S_2^j$ of (17), whose envelopes are the nuisance errors, it gives the $o_p(n^{-1/2})$ of Lemma 3.
--
--   **Formalization Note** The supremum is an `ENNReal` supremum of `ENNReal.ofReal |…|`, and the probability is the outer measure of the event, so no measurability of the supremum is presupposed. The sample is `Measure.pi` over a `Fintype` index type. The constant is $16\sum_k J_k$ with $J_k$ a chaining term built from $N_H(4^{-k-1},\Pi)$; its explicit value is not part of the statement.
-- source:
--   Zhou, Athey, Wager, Offline Multi-Action Policy Learning: Generalization and Optimization, arXiv:1810.04778v2 (2018): role of Theorem 2 (uniform concentration, p. 18) and Lemma 2 (p. 19), as applied in the proof of Lemma 3 (App. E, pp. 63-67, eq. (61)); proof by symmetrization and Dudley chaining with Hamming covering numbers (Definition 4, p. 13).

import Mathlib
import Definitions.hex_86.hex_a1.Def_OfflinePolicyLearning_Regret_Hamming

open MeasureTheory

namespace OfflinePolicyLearning.Regret
theorem uniform_pair_tail_bound {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {d : ℕ}
    (Pol : Set (X → Fin d)) (hPol : Pol.Nonempty) (hPmeas : ∀ π ∈ Pol, Measurable π)
    (hperm : ∀ (m : ℕ) (s : Fin m → Fin d),
      MeasurableSet {x : Fin m → X | ∃ π ∈ Pol, ∀ i, π (x i) = s i})
    (hκ : entropyIntegral Pol ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure W) [IsProbabilityMeasure ν] (χ : W → X), Measurable χ →
      ∀ (φ : W → Fin d × Fin d → ℝ), (∀ l, Measurable fun w => φ w l) →
      (∀ w l, φ w (l, l) = 0) →
      ∀ (β : W → ℝ), Measurable β → Integrable β ν → (∀ w l, |φ w l| ≤ β w) →
      ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (c : ENNReal), c ≠ 0 → c ≠ ⊤ →
        (Measure.pi fun _ : ι => ν)
          {Z | c ≤ ⨆ πa ∈ Pol, ⨆ πb ∈ Pol, ENNReal.ofReal
            |∑ i, (φ (Z i) (πa (χ (Z i)), πb (χ (Z i))) -
              ∫ w, φ w (πa (χ w), πb (χ w)) ∂ν)|}
          ≤ ENNReal.ofReal C *
              ((Fintype.card ι : ENNReal) * ∫⁻ w, ENNReal.ofReal (β w ^ 2) ∂ν) ^ (1 / 2 : ℝ) / c := by sorry
end OfflinePolicyLearning.Regret
