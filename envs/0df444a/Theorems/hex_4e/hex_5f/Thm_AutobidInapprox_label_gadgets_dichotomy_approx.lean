-- Prove2me | Theorems.hex_4e.hex_5f.Thm_AutobidInapprox_label_gadgets_dichotomy_approx
-- name    : AutobidInapprox.label_gadgets_dichotomy_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:20:08.933833+00:00
-- url     : https://prove2.me/theorems/4e5f8737-9bc5-5f35-9150-526d48d24185
-- title:
--   Label gadgets side by side under $\beta$-approximate equilibria: every $m_{u,\sigma}\in[1,1+\epsilon']\cup[(1-\beta)M,M]$, at most one high per vertex
-- statement:
--   This is the label-assignment dichotomy of Section 3.2 (p. 14: "for any $K\ge M|\Sigma|/\epsilon'$, Lemma 3.6 implies that every multiplier in the label assignment satisfies $m_{u,\sigma}\in[1,1+\epsilon']\cup\{M\}$") for **all vertices at once**, under **approximate** autobidding equilibria (Definition 2.5, Remark 2.7).
--
--   Consider $d$ label-assignment gadgets (valuation profile (5)) placed side by side, one for each vertex $u$. Gadget $u$ has autobidders $(u,\sigma)$ for $\sigma\in L$, where $|L|\ge2$, and parameters $\eta>0$, $M\ge1$, $K>0$. Let $0\le\beta<1$, and suppose
--
--   $$
--   M|L|+K\le(1-\beta)^2(|L|+K)(1+\epsilon')\qquad\text{and}\qquad M|L|+K\le(1-\beta)K(1+\epsilon').
--   $$
--
--   Then every $\beta$-approximate autobidding equilibrium $(m,x)$ of the combined instance satisfies:
--
--   1. for every vertex $u$ and label $\sigma$, $m_{u,\sigma}\le1+\epsilon'$ or $m_{u,\sigma}\ge(1-\beta)M$;
--   2. if moreover $1+\epsilon'<(1-\beta)M$, then each vertex has at most one high label: if $\sigma\ne\sigma'$ and $m_{u,\sigma}\ge(1-\beta)M$, then $m_{u,\sigma'}\le1+\epsilon'$.
--
--   So every approximate equilibrium encodes a partial labeling of the vertices, in the Boolean form expected by the [robust AND gadget](p2m:theorem/b64fe854-4f0a-52b4-91d5-056d331f30eb). This combines [the single-gadget dichotomy](p2m:theorem/6a2802ac-99b2-5ab6-b0f6-277b520ddb63) with [the restriction of an approximate equilibrium to each gadget](p2m:theorem/fede6cd7-07ae-5631-92f4-7174021e1368) (Lemma 3.7).
--
--   **Formalization Note** The combined instance is `labelGadgets d L η M K`, with autobidders `Fin d × L`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.2, p. 14 ('for any K >= M|Sigma|/eps', Lemma 3.6 implies that every multiplier in the label assignment satisfies m_{u,sigma} in [1,1+eps'] U {M}'); Lemmas 3.6 and 3.7; Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Label assignment dichotomy for all vertices, approximate equilibria** (arXiv:2602.09110v1,
Section 3.2, p. 14: "for any `K ≥ M|Σ|/ε′`, Lemma 3.6 implies that every multiplier in the label
assignment satisfies `m_{u,σ} ∈ [1, 1 + ε′] ∪ {M}`"; Lemmas 3.6 and 3.7; Definition 2.5 and
Remark 2.7). In every `β`-approximate equilibrium of `d` label-assignment gadgets side by side, if
`M|L| + K ≤ (1 − β)²(|L| + K)(1 + ε′)` and `M|L| + K ≤ (1 − β) K (1 + ε′)`, then every multiplier
`m_{u,σ}` is at most `1 + ε′` or at least `(1 − β) M`; and if `1 + ε′ < (1 − β) M`, then each vertex
`u` has at most one high label. -/
theorem label_gadgets_dichotomy_approx (d : ℕ) {L : Type} [Fintype L] (η M K β ε' : ℝ)
    (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1) (hL : 2 ≤ Fintype.card L)
    (hK1 : M * Fintype.card L + K ≤ (1 - β) ^ 2 * (Fintype.card L + K) * (1 + ε'))
    (hK2 : M * Fintype.card L + K ≤ (1 - β) * K * (1 + ε'))
    (m : Fin d × L → ℝ) (x : Fin d × L → Fin d × Option L → ℝ)
    (h : (labelGadgets d L η M K).IsApproxEquilibrium β m x) :
    (∀ u σ, m (u, σ) ≤ 1 + ε' ∨ (1 - β) * M ≤ m (u, σ)) ∧
      (1 + ε' < (1 - β) * M → ∀ u σ σ', σ ≠ σ' → (1 - β) * M ≤ m (u, σ) → m (u, σ') ≤ 1 + ε') := by
  sorry

end AutobidInapprox
