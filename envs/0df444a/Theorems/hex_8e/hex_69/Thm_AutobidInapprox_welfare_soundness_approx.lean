-- Prove2me | Theorems.hex_8e.hex_69.Thm_AutobidInapprox_welfare_soundness_approx
-- name    : AutobidInapprox.welfare_soundness_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:48:20.253959+00:00
-- url     : https://prove2.me/theorems/8e692efe-e987-5202-82f9-e66a420cf172
-- title:
--   Incumbent welfare soundness under $\beta$-approximate equilibria (Theorem 3.14)
-- statement:
--   This is the welfare analogue of the soundness argument in the proof of Theorem 3.10, applied to the incumbent part of the welfare bound (9) that underlies Theorem 3.14. It is stated for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). In the paper, the incumbent edge autobidder of an edge collects most of its incumbent item exactly when some $m_{e,\sigma}=M$. Otherwise it collects only about $(1+\epsilon)/M$. Soundness of label cover then caps the number of edges of the first kind.
--
--   Let $L$ be a label-cover instance with left vertices $U$, right vertices $V$, alphabet $\Sigma$, edges $E$ (edge $e$ joins $u_e$ and $v_e$) and projections $\Pi_e$. Assume every labeling satisfies at most $\delta_{\mathrm{LC}}|E|$ edges, with $\delta_{\mathrm{LC}}\ge0$.
--
--   Consider an autobidding instance with maximum multiplier $M$ that contains:
--
--   1. for every edge $e$, an edge gadget (Tables 4 and 5) with incumbent item $\iota_e$ and label autobidders $c_{e,\sigma}$;
--   2. label autobidders $\ell_1(u,\sigma)$ and $\ell_2(v,\sigma)$.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium. Assume $\epsilon>0$, $\beta\ge0$, $\beta(1+\epsilon)<\epsilon$, $1+\beta<M$, $\beta+(1+\epsilon)/M<1$, $\delta\ge0$ and $(1+\beta)(1+\delta)<(1+\epsilon)M$. Suppose:
--
--   1. **(dichotomy)** every label multiplier is $\le1+\epsilon'$ or $\ge(1-\beta)M$, where $1+\epsilon'<(1-\beta)M$;
--   2. **(uniqueness)** if one label of a vertex is high, all its other labels are low;
--   3. **(AND gadgets)** if $m_{\ell_1(u_e,\sigma)}\le1+\epsilon'$ or $m_{\ell_2(v_e,\Pi_e(\sigma))}\le1+\epsilon'$, then $m_{c_{e,\sigma}}\le1+\delta$.
--
--   Then the total value collected on the incumbent edge items satisfies
--
--   $$
--   \sum_{e\in E}\sum_i x_{i,\iota_e}\,v_{i,\iota_e}\ \le\ \delta_{\mathrm{LC}}|E|+|E|\Big(1-\min\Big\{1,\ (1-\beta)^2\Big(\frac{1+\epsilon}{1+\beta}-\frac{1+\delta}{M}\Big)\Big\}+\frac{1+\epsilon}{M}\Big).
--   $$
--
--   When $\beta$, $\delta$ and $(1+\epsilon)/M$ are small, the bracket is small. The incumbent welfare in a soundness instance is then roughly $\delta_{\mathrm{LC}}|E|$. A satisfiable instance instead has an equilibrium with incumbent welfare about $|E|$. Together with the edge-item welfare $(1+\epsilon)|E|$, this is the factor-$2$ welfare gap of Theorem 3.14.
--
--   **Formalization Note** The hypotheses are the conclusions of the [label-gadget dichotomy](p2m:theorem/4e5f8737-9bc5-5f35-9150-526d48d24185) and the [robust AND gadget](p2m:theorem/b64fe854-4f0a-52b4-91d5-056d331f30eb), taken as inputs.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, welfare bound (9) (p. 16), Lemma 3.13, Theorem 3.14; soundness argument in the proof of Theorem 3.10 (pp. 28-29); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare soundness under approximate equilibria** (arXiv:2602.09110v1, welfare bound (9),
p. 16, Lemma 3.13 and Theorem 3.14, combined with the soundness argument in the proof of
Theorem 3.10, pp. 28-29; Definition 2.5 and Remark 2.7). Same setting as
`revenue_soundness_approx`: a label-cover instance `L` in which every labeling satisfies at most a
`δ_LC` fraction of the edges, one edge gadget per edge whose label autobidders `c_{e,σ}` are AND
outputs of the endpoint label autobidders, and a `β`-approximate equilibrium in which the label
multipliers obey the dichotomy/uniqueness hypotheses and the AND gadgets force
`m_{c_{e,σ}} ≤ 1 + δ` whenever an input is `≤ 1 + ε′`. Then the total value collected on the
incumbent edge items is at most
`δ_LC |E| + |E| (1 − min(1, (1 − β)² ((1 + ε)/(1 + β) − (1 + δ)/M)) + (1 + ε)/M)`. -/
theorem welfare_soundness_approx {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (δLC : ℝ) (hδLC : 0 ≤ δLC) (hL : L.AtMostSat δLC) (I : Instance N S) (ε ε' β δ : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M)
    (hM2 : β + (1 + ε) / I.M < 1) (hδ : 0 ≤ δ) (hMδ : (1 + β) * (1 + δ) < (1 + ε) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hgap : 1 + ε' < (1 - β) * I.M)
    (hd₁ : ∀ u σ, m (ℓ₁ u σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₁ u σ))
    (hd₂ : ∀ v σ, m (ℓ₂ v σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₂ v σ))
    (hu₁ : ∀ u σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₁ u σ) → m (ℓ₁ u σ') ≤ 1 + ε')
    (hu₂ : ∀ v σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₂ v σ) → m (ℓ₂ v σ') ≤ 1 + ε')
    (hAND : ∀ e σ, (m (ℓ₁ (L.edge e).1 σ) ≤ 1 + ε' ∨ m (ℓ₂ (L.edge e).2 (L.proj e σ)) ≤ 1 + ε') →
      m (c e σ) ≤ 1 + δ) :
    ∑ e, ∑ i, x i (incItem e) * I.val i (incItem e) ≤
      δLC * L.m + L.m * (1 - min 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / I.M)) +
        (1 + ε) / I.M) := by
  sorry

end AutobidInapprox
