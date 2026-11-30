-- Prove2me | Theorems.hex_90.hex_e0.Thm_FoundationsML_ModelSelection_binEntropy_le_log_two_sub_sq
-- name    : FoundationsML.ModelSelection.binEntropy_le_log_two_sub_sq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:16:41.770182+00:00
-- url     : https://prove2.me/theorems/90e031e0-7391-4691-b7cd-7f45a84e582f
-- title:
--   Binary entropy bound $H(p)\le\log 2-2(p-\tfrac12)^2$
-- statement:
--   A quadratic upper bound on the binary entropy.
--
--   For $p\in[0,1]$ let $H(p)=-p\log p-(1-p)\log(1-p)$ be the binary entropy in nats (with $0\log0=0$). Then
--   $$H(p)\le\log2-2\Big(p-\frac12\Big)^2.$$
--
--   Equivalently, $\mathrm{KL}\big(\mathrm{Ber}(p)\,\|\,\mathrm{Ber}(\tfrac12)\big)=\log2-H(p)\ge2(p-\tfrac12)^2$, which is Pinsker's inequality for a biased coin against the fair coin. In Section 4.7 it is the inequality behind the claim that the logistic loss $\Phi(u)=\log_2(1+e^u)$ satisfies the assumption of Theorem 4.7 with $s=2$ and $c=1/\sqrt2$: there the optimal pointwise loss is $H(\eta(x))/\log2$ and $L_\Phi(x,0)=1$.
--
--   **Formalization Note.** $H$ is Mathlib's `Real.binEntropy`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, p. 77 (logistic-loss case of Theorem 4.7, s = 2, c = 1/sqrt 2); the inequality is Pinsker's inequality (Cover & Thomas, Elements of Information Theory, 2nd ed., Lemma 11.6.1) for Bernoulli(p) vs Bernoulli(1/2)

import Mathlib

namespace FoundationsML.ModelSelection

/-- Quadratic upper bound on the binary entropy (in nats), `H(p) ≤ log 2 − 2 (p − 1/2)^2`
for `p ∈ [0,1]`: Pinsker's inequality `KL(Ber(p) ‖ Ber(1/2)) ≥ 2 (p − 1/2)^2` for a coin against
the fair coin. It is the inequality behind the logistic-loss case of Theorem 4.7 (Mohri,
Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 77). -/
theorem binEntropy_le_log_two_sub_sq (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy p ≤ Real.log 2 - 2 * (p - 1 / 2) ^ 2 := by sorry

end FoundationsML.ModelSelection
