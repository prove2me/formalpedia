-- Prove2me | Theorems.hex_51.hex_39.Thm_AutobidInapprox_revenue_soundness_approx
-- name    : AutobidInapprox.revenue_soundness_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:45:33.234656+00:00
-- url     : https://prove2.me/theorems/5139679b-7885-569e-b6e5-f6ba1f934c67
-- title:
--   Revenue soundness under $\beta$-approximate equilibria (Theorem 3.10, soundness)
-- statement:
--   This is the soundness half of the proof of Theorem 3.10 (revenue hardness), stated for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). In the paper, the argument sets $z_{u,\sigma}=\mathbb 1(m_{u,\sigma}=M)$, uses Lemma 3.6 to get $\sum_\sigma z_{u,\sigma}\le1$, uses the AND gadget (6) to get $z_{e,\sigma}=z_{u,\sigma}\wedge z_{v,\Pi_e(\sigma)}$, and concludes from (7) that the revenue is at most $\delta_{\mathrm{LC}}|E|$ plus lower-order terms whenever every labeling satisfies at most a $\delta_{\mathrm{LC}}$ fraction of the edges. Here "high" means $m\ge(1-\beta)M$ and "low" means $m\le 1+\epsilon'$.
--
--   Let $L$ be a label-cover instance with left vertices $U$, right vertices $V$, alphabet $\Sigma$, edge list $E$ (edge $e$ joins $u_e\in U$ and $v_e\in V$) and projections $\Pi_e:\Sigma\to\Sigma$. Assume every labeling of $L$ satisfies at most $\delta_{\mathrm{LC}}|E|$ edges, with $\delta_{\mathrm{LC}}\ge0$.
--
--   Consider an autobidding instance with maximum multiplier $M$ that contains:
--
--   1. for every edge $e$, an edge gadget (Tables 4 and 5) with edge autobidder $E_e$, edge item $e$, and label autobidders $c_{e,\sigma}$ ($\sigma\in\Sigma$);
--   2. label autobidders $\ell_1(u,\sigma)$ for $u\in U$ and $\ell_2(v,\sigma)$ for $v\in V$.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium, with $\epsilon>0$, $\beta(1+\epsilon)<\epsilon$ and $\delta\ge0$. Suppose:
--
--   1. **(dichotomy)** every label multiplier $m_{\ell_1(u,\sigma)}$ and $m_{\ell_2(v,\sigma)}$ is either $\le1+\epsilon'$ or $\ge(1-\beta)M$, where $1+\epsilon'<(1-\beta)M$;
--   2. **(uniqueness)** if one label of a vertex is high, every other label of that vertex is low;
--   3. **(AND gadgets)** for every edge $e$ and label $\sigma$, if $m_{\ell_1(u_e,\sigma)}\le1+\epsilon'$ or $m_{\ell_2(v_e,\Pi_e(\sigma))}\le1+\epsilon'$, then $m_{c_{e,\sigma}}\le1+\delta$.
--
--   Then the total payment of the edge autobidders for their edge items satisfies
--
--   $$
--   \sum_{e\in E}x_{E_e,e}\,p_e\ \le\ \delta_{\mathrm{LC}}\,|E|+|E|\,\frac{1+\delta}{M},
--   $$
--
--   where $p_e$ is the highest competing bid on item $e$.
--
--   Combined with the completeness bound (8), this is the revenue gap behind Theorem 3.10: when $M\ge(1+\delta)/\delta_{\mathrm{LC}}$, the edge revenue is at most $2\delta_{\mathrm{LC}}|E|$ in a soundness instance, while a satisfiable instance admits an equilibrium with revenue about $|E|$. Hypotheses 1 and 2 are the conclusions of the [label-gadget dichotomy](p2m:theorem/4e5f8737-9bc5-5f35-9150-526d48d24185), and hypothesis 3 is the conclusion of the [robust AND gadget](p2m:theorem/b64fe854-4f0a-52b4-91d5-056d331f30eb).
--
--   **Formalization Note** The vertex and edge sets are indexed by `Fin L.a`, `Fin L.b` and `Fin L.m`, matching the `LabelCover` definition; the gadget hypotheses are taken as inputs rather than derived from a concrete instance.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 3.10, soundness part (pp. 28-29), revenue bound (7) (p. 15), Lemma 3.6 and AND gadget (6); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Soundness of the revenue reduction under approximate equilibria** (arXiv:2602.09110v1, proof
of Theorem 3.10, soundness part, pp. 28-29, with revenue bound (7), p. 15; Definition 2.5 and
Remark 2.7). Let `L` be a label-cover instance in which every labeling satisfies at most a `δ_LC`
fraction of the edges. Consider an instance containing, for every edge `e`, an edge gadget whose
label autobidders `c_{e,σ}` are the outputs of AND gadgets fed by the label autobidders
`ℓ₁(u, σ)` and `ℓ₂(v, Π_e(σ))` of the endpoints `(u, v)` of `e`. Let `(m, x)` be a `β`-approximate
equilibrium with `β(1 + ε) < ε` and `δ ≥ 0` in which:
1. (label dichotomy) every label multiplier is `≤ 1 + ε′` or `≥ (1 − β) M`, at most one per vertex is
   high, and `1 + ε′ < (1 − β) M`;
2. (AND gadgets) if either input of the AND gadget of `(e, σ)` is `≤ 1 + ε′` then
   `m_{c_{e,σ}} ≤ 1 + δ`.
Then the total payment of the edge autobidders for their edge items is at most
`δ_LC |E| + |E| (1 + δ)/M`. -/
theorem revenue_soundness_approx {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (δLC : ℝ) (hδLC : 0 ≤ δLC) (hL : L.AtMostSat δLC) (I : Instance N S) (ε ε' β δ : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hβ : β * (1 + ε) < ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hgap : 1 + ε' < (1 - β) * I.M)
    (hd₁ : ∀ u σ, m (ℓ₁ u σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₁ u σ))
    (hd₂ : ∀ v σ, m (ℓ₂ v σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₂ v σ))
    (hu₁ : ∀ u σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₁ u σ) → m (ℓ₁ u σ') ≤ 1 + ε')
    (hu₂ : ∀ v σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₂ v σ) → m (ℓ₂ v σ') ≤ 1 + ε')
    (hAND : ∀ e σ, (m (ℓ₁ (L.edge e).1 σ) ≤ 1 + ε' ∨ m (ℓ₂ (L.edge e).2 (L.proj e σ)) ≤ 1 + ε') →
      m (c e σ) ≤ 1 + δ) :
    ∑ e, x (edgeB e) (edgeItem e) * I.highestOther m (edgeB e) (edgeItem e) ≤
      δLC * L.m + L.m * ((1 + δ) / I.M) := by
  sorry

end AutobidInapprox
