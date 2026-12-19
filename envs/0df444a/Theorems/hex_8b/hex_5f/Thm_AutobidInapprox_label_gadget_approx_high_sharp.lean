-- Prove2me | Theorems.hex_8b.hex_5f.Thm_AutobidInapprox_label_gadget_approx_high_sharp
-- name    : AutobidInapprox.label_gadget_approx_high_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:19:32.903488+00:00
-- url     : https://prove2.me/theorems/8b5fe472-d51f-5a9e-adb4-fe27b574a196
-- title:
--   High label multipliers can drop to $M/(1+\beta)$ under $\beta$-approximate equilibria
-- statement:
--   This result shows how far the "high" side of the label-gadget dichotomy can drop under **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). For exact equilibria, the second bullet of Lemma 3.6 says that a label autobidder with a high multiplier has $m_\sigma=M$. The [approximate dichotomy](p2m:theorem/6a2802ac-99b2-5ab6-b0f6-277b520ddb63) only guarantees $m_\sigma\ge(1-\beta)M$.
--
--   Consider the label assignment gadget (equation (5), Table 1) with two labels $\sigma\in\{0,1\}$ and scale $\eta=1$. Autobidder $\sigma$ values the shared item at $K$, its own item at $M$, and the other label's item at $1$. Let $0\le\beta<1$, $M\ge1+\beta$, $K>0$ and $M-1\le\beta(K+1)$. Then the multipliers
--
--   $$
--   m_0=\frac{M}{1+\beta},\qquad m_1=1
--   $$
--
--   are part of a $\beta$-approximate autobidding equilibrium of the gadget in which label $0$ wins the whole shared item. Label $0$ is "high", but its multiplier is only $M/(1+\beta)<M$ when $\beta>0$.
--
--   Consequently, the high side cannot be strengthened beyond $m_\sigma\ge M/(1+\beta)$. Since $\frac1{1+\beta}\ge1-\beta$, the threshold $(1-\beta)M$ of the approximate dichotomy is within a factor $(1-\beta^2)$ of optimal. The [companion result for the low side](p2m:theorem/ff5dc51f-4f32-5753-afd2-0c6bf67cabdc) shows that low multipliers can reach $1/(1-\beta)$.
--
--   **Formalization Note** In the equilibrium, label $0$ wins the shared item and its own item, and label $1$ wins its own item. Label $1$'s pacing constraint holds with equality, $M=(1+\beta)m_0$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.6 second bullet and its proof (pp. 12-13), equation (5) and Table 1 (p. 12); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **How small a "high" label multiplier can be under approximate equilibria**
(arXiv:2602.09110v1, Lemma 3.6, second bullet, and its proof, pp. 12-13, Table 1; Definition 2.5
and Remark 2.7). For the label assignment gadget with two labels, `η = 1`, `0 ≤ β < 1`,
`M ≥ 1 + β`, `K > 0` and `M − 1 ≤ β (K + 1)`, the multipliers `m_0 = M/(1 + β)` and `m_1 = 1` are
part of a `β`-approximate autobidding equilibrium in which label `0` wins the shared item. Thus
the "high" side of the approximate dichotomy cannot be strengthened from `m_σ ≥ (1 − β) M` to
`m_σ ≥ c M` for any `c > 1/(1 + β)`; in particular `m_σ = M` (Lemma 3.6 for exact equilibria)
fails as soon as `β > 0`. -/
theorem label_gadget_approx_high_sharp (β M K : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hM : 1 + β ≤ M) (hK : 0 < K) (hKM : M - 1 ≤ β * (K + 1)) :
    ∃ x : Fin 2 → Option (Fin 2) → ℝ, (labelGadget (Fin 2) 1 M K).IsApproxEquilibrium β
        ![M / (1 + β), 1] x ∧ x 0 none = 1 := by
  sorry

end AutobidInapprox
