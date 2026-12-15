-- Prove2me | Theorems.hex_b5.hex_0c.Thm_InfoCausalityTLM_eq_A11
-- name    : InfoCausalityTLM.eq_A11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:37.722792+00:00
-- url     : https://prove2.me/theorems/b50ccd3f-0af9-58d8-8e38-e1f99b3611b6
-- title:
--   Eq. (A11) (corrected: summation index $x_1$) — vanishing-capacity quadratic consequence of generalized IC for the channels (A6)
-- statement:
--   Let $P$ be a binary non-signaling box with $P(b\mid y)>0$ for all $b,y$ (i.e. $|\langle b_y\rangle|<1$), let $\varepsilon\in[-1,1]$ give Alice's input law (5), $P(x_0,x_1)=\tfrac14(1+(-1)^{x_0\oplus x_1}\varepsilon)$, and let $f:\{0,1\}^3\to\mathbb R$. Suppose the generalized IC inequality (2) holds for the channel (A6), $P(m'\mid m)=\tfrac12+(-1)^{m'}\tfrac{e_c}{2}f_m$, for every sufficiently small $e_c>0$. Then, with $\chi^b_{x_0,x_1,y}=\sum_af_{x_0,x_1,a}P(a,b\mid x_0\oplus x_1,y)$ (A7) and $P(x_1\mid x_0)=P(x_0,x_1)/\sum_{x_1'}P(x_0,x_1')$,
--
--   $$
--   -\sum_b\frac{\big(\sum_{x_0,x_1}\chi^b_{x_0,x_1,0}P(x_0,x_1)\big)^2}{P(b\mid y=0)}
--   +\frac12\sum_{x_0,b,y}(-1)^y\frac{\big(\sum_{x_1}\chi^b_{x_0,x_1,y}P(x_1\mid x_0)\big)^2}{P(b\mid y)}
--   +\sum_{x_0,x_1}P(x_0,x_1)\sum_b\frac{(\chi^b_{x_0,x_1,1})^2}{P(b\mid y=1)}
--   $$
--
--   $$
--   \le-\Big(\sum_{x_0,x_1,a}f_{x_0,x_1,a}P(a\mid x_0\oplus x_1)P(x_0,x_1)\Big)^2+\sum_{x_0,x_1,a}P(a\mid x_0\oplus x_1)P(x_0,x_1)f_{x_0,x_1,a}^2 .
--   $$
--
--   Differences from the source:
--   - correction: summation index $\sum_{x_0,x_a,a}$ on the right side → $\sum_{x_0,x_1,a}$; reason: typo, the summand depends on $x_1$ and $x_a$ occurs nowhere else in the paper (page image, p. 6)
--   - reading: $P(x_0,x_1)$ and the factor $\tfrac12$ → the input law (5) of the protocol, whose $x_0$-marginal is $\tfrac12$; reason: (A11) is derived for the protocol's law (5) and the $\tfrac12$ is $P(x_0=j)$ from (A1)–(A2); for a law with non-uniform $x_0$-marginal the printed form is not the second-order coefficient
--   - reading: "the following implication of the IC statement in Eq. (2)" in the limit $e_c\to0$ → hypothesis that (2) holds for the channel (A6) with parameters $(e_c,f)$ for all sufficiently small $e_c>0$; reason: this is exactly the family of IC instances the limit uses; it is implied by `ParityGIC`
--   - encoding: $P(b\mid y)$ in denominators → hypothesis $|\langle b_y\rangle|<1$; reason: nondegeneracy condition (the paper's "nonzero local marginals", p. 3) that excludes only the cases where the printed fractions are undefined
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Eq. (A11), p. 6

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol

namespace InfoCausalityTLM

/-- Gachechiladze and Miklin, arXiv:2609.10508v1, Eq. (A11), p. 6: the vanishing-capacity
consequence of generalized IC (2) for the channel (A6). For a non-signaling box with
`P(b|y) > 0`, the input law (5) with `ε ∈ [−1, 1]` and any `f : {0,1}³ → ℝ`, if (2) holds for the
channel (A6) with parameters `(e_c, f)` for every sufficiently small `e_c > 0`, then, with
`χ^b_{x0,x1,y} = ∑_a f_{x0,x1,a} P(a, b | x0 ⊕ x1, y)` (A7),
`−∑_b (∑_{x0,x1} χ^b_{x0,x1,0} P(x0,x1))² / P(b|y=0)
  + ½ ∑_{x0,b,y} (−1)^y (∑_{x1} χ^b_{x0,x1,y} P(x1|x0))² / P(b|y)
  + ∑_{x0,x1} P(x0,x1) ∑_b (χ^b_{x0,x1,1})² / P(b|y=1)
 ≤ −(∑_{x0,x1,a} f_{x0,x1,a} P(a|x0⊕x1) P(x0,x1))² + ∑_{x0,x1,a} P(a|x0⊕x1) P(x0,x1) f²_{x0,x1,a}`. -/
theorem eq_A11 (P : Behaviour) (hP : IsNSBox P) (hB : ∀ y, |corrB P y| < 1)
    (ε : ℝ) (hε0 : -1 ≤ ε) (hε1 : ε ≤ 1) (f : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hIC : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      gicLHS P ε (channelA6 e f) ≤ gicRHS P ε (channelA6 e f)) :
    let χ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
      (fun x0 x1 y b => ∑ a, f x0 x1 a * P a b (x0 + x1) y);
    let condX : Fin 2 → Fin 2 → ℝ :=
      (fun x0 x1 => inputLaw ε x0 x1 / ∑ x1', inputLaw ε x0 x1');
    -(∑ b, (∑ x0, ∑ x1, χ x0 x1 0 b * inputLaw ε x0 x1) ^ 2 / margB P b 0)
      + 1 / 2 * ∑ x0, ∑ b, ∑ y, sgn y * (∑ x1, χ x0 x1 y b * condX x0 x1) ^ 2 / margB P b y
      + ∑ x0, ∑ x1, inputLaw ε x0 x1 * ∑ b, χ x0 x1 1 b ^ 2 / margB P b 1
    ≤ -(∑ x0, ∑ x1, ∑ a, f x0 x1 a * margA P a (x0 + x1) * inputLaw ε x0 x1) ^ 2
      + ∑ x0, ∑ x1, ∑ a, margA P a (x0 + x1) * inputLaw ε x0 x1 * f x0 x1 a ^ 2 := by sorry

end InfoCausalityTLM
