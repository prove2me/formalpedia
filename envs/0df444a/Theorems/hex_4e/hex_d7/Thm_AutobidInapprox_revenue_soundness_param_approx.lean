-- Prove2me | Theorems.hex_4e.hex_d7.Thm_AutobidInapprox_revenue_soundness_param_approx
-- name    : AutobidInapprox.revenue_soundness_param_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:08:34.997519+00:00
-- url     : https://prove2.me/theorems/4ed72cd4-2ee6-5166-b337-fba0e0e62e2d
-- title:
--   Revenue $\le 2\delta|E|$ for $M\ge(1+\delta)/\delta_{LC}$ under $\beta$-approximate equilibria (Theorem 3.10)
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
--   Suppose moreover that the maximum multiplier is large enough, $M\ge(1+\delta)/\delta_{\mathrm{LC}}$, i.e. $1+\delta\le\delta_{\mathrm{LC}}M$. Then the total payment of the edge autobidders for their edge items satisfies
--
--   $$
--   \sum_{e\in E}x_{E_e,e}\,p_e\ \le\ 2\,\delta_{\mathrm{LC}}\,|E|,
--   $$
--
--   where $p_e$ is the highest competing bid on item $e$.
--
--   In the paper this is the step "(7) implies that Revenue $\le 3\delta|E|$ when $M\ge(1+\epsilon)/\delta$" (the third $\delta|E|$ there absorbs the gadget revenue). The [completeness bound](p2m:theorem/decc8667-564e-545d-8a7e-9d3c05178b29) gives edge revenue at least $(1-\beta)|E|$ in a satisfiable instance, so the revenue gap is at least $(1-\beta)/(2\delta_{\mathrm{LC}})$, which is unbounded as $\delta_{\mathrm{LC}}\to0$. Hypotheses 1 and 2 are the conclusions of the [label-gadget dichotomy](p2m:theorem/4e5f8737-9bc5-5f35-9150-526d48d24185), and hypothesis 3 is the conclusion of the [robust AND gadget](p2m:theorem/b64fe854-4f0a-52b4-91d5-056d331f30eb).
--   **Formalization Note** The vertex and edge sets are indexed by `Fin L.a`, `Fin L.b` and `Fin L.m`, matching the `LabelCover` definition; the gadget hypotheses are taken as inputs rather than derived from a concrete instance.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 3.10, soundness part (pp. 28-29: 'Revenue ≤ 3δ|E| when M ≥ (1+ε)/δ'), revenue bound (7) (p. 15); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue soundness with the parameter choice `M ≥ (1 + δ)/δ_LC`** (arXiv:2602.09110v1, proof
of Theorem 3.10, p. 28-29: "(7) implies that Revenue ≤ 3δ|E| ... when M ≥ (1 + ε)/δ"; Definition 2.5
and Remark 2.7). In the setting of `revenue_soundness_approx`, if moreover `1 + δ ≤ δ_LC M`, then the
total payment of the edge autobidders for their edge items is at most `2 δ_LC |E|`. -/
theorem revenue_soundness_param_approx {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (δLC : ℝ) (hδLC : 0 ≤ δLC) (hL : L.AtMostSat δLC) (I : Instance N S) (ε ε' β δ : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hβ : β * (1 + ε) < ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hgap : 1 + ε' < (1 - β) * I.M) (hMδ : 1 + δ ≤ δLC * I.M)
    (hd₁ : ∀ u σ, m (ℓ₁ u σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₁ u σ))
    (hd₂ : ∀ v σ, m (ℓ₂ v σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₂ v σ))
    (hu₁ : ∀ u σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₁ u σ) → m (ℓ₁ u σ') ≤ 1 + ε')
    (hu₂ : ∀ v σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₂ v σ) → m (ℓ₂ v σ') ≤ 1 + ε')
    (hAND : ∀ e σ, (m (ℓ₁ (L.edge e).1 σ) ≤ 1 + ε' ∨ m (ℓ₂ (L.edge e).2 (L.proj e σ)) ≤ 1 + ε') →
      m (c e σ) ≤ 1 + δ) :
    ∑ e, x (edgeB e) (edgeItem e) * I.highestOther m (edgeB e) (edgeItem e) ≤
      2 * δLC * L.m := by
  sorry

end AutobidInapprox
