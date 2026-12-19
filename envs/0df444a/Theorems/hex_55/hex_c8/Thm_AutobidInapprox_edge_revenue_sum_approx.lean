-- Prove2me | Theorems.hex_55.hex_c8.Thm_AutobidInapprox_edge_revenue_sum_approx
-- name    : AutobidInapprox.edge_revenue_sum_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:37:36.955662+00:00
-- url     : https://prove2.me/theorems/55c8751b-6210-5cbc-8c3b-6cdfecd09e16
-- title:
--   Total edge revenue under $\beta$-approximate equilibria (bounds (7)-(8))
-- statement:
--   This is the edge part of the revenue bounds (7) and (8) of Section 3.2 for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7), with robust notions of satisfied and violated edges. In the paper, (7) bounds the revenue by $\sum_{e\in E}\bigvee_{\sigma\in\Sigma}\mathbb 1(m_{e,\sigma}=M)+|E|(1+\epsilon)/M$ plus the negligible gadget revenue. Bound (8) gives a matching lower bound for a good labeling.
--
--   Let $E$ be a finite set of edges, and suppose the instance contains, for every $e\in E$, an edge gadget (Tables 4 and 5):
--
--   - an edge autobidder $E_e$ values its edge item at $1+\epsilon$;
--   - the autobidders $c_{e,\sigma}$, with multipliers $m_{e,\sigma}$, value that item at $1/M$.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $\beta(1+\epsilon)<\epsilon$, and let $\delta\ge0$. Write $R_{\mathrm{edge}}=\sum_{e\in E}x_{E_e,e}\,p_e$ for the total payment of the edge autobidders for their edge items. Then
--
--   $$
--   (1-\beta)\,\big|\{e:\exists\sigma,\ m_{e,\sigma}\ge(1-\beta)M\}\big|\ \le\ R_{\mathrm{edge}}\ \le\ \big|\{e:\exists\sigma,\ m_{e,\sigma}>1+\delta\}\big|+|E|\,\frac{1+\delta}M .
--   $$
--
--   When the AND gadgets force every $m_{e,\sigma}$ to be either $\ge(1-\beta)M$ or $\le1+\delta$ (see the [robust AND gadget](p2m:theorem/b64fe854-4f0a-52b4-91d5-056d331f30eb)), both counts equal the number of satisfied edges. The edge revenue is then, up to a factor $1-\beta$ and an additive $|E|(1+\delta)/M$, the number of edges satisfied by the encoded labeling. This gap drives the revenue hardness.
--
--   **Formalization Note** The per-edge statement is [the edge-item revenue lemma](p2m:theorem/153962b8-eb3e-5a2d-b5f9-360d5a521cd7).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, revenue bounds (7) and (8) (p. 15), Table 4 and the edge-autobidder paragraph (p. 14); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Total edge revenue under approximate equilibria** (arXiv:2602.09110v1, revenue bounds (7)
and (8), p. 15, with Table 4 and the edge-autobidder paragraph, p. 14; Definition 2.5 and
Remark 2.7). Let an instance contain one edge gadget for every edge `e` of a finite set `E`, and let
`(m, x)` be a `β`-approximate autobidding equilibrium with `β(1 + ε) < ε`; let `δ ≥ 0`. Then the
total payment of the edge autobidders for their edge items is at least `(1 − β)` times the number of
edges having a label with `m_{e,σ} ≥ (1 − β) M`, and at most the number of edges having a label with
`m_{e,σ} > 1 + δ` plus `|E|(1 + δ)/M`. -/
theorem edge_revenue_sum_approx {N S L E : Type} [Fintype N] [Fintype S] [Fintype E]
    (I : Instance N S) (ε β δ : ℝ) (edgeB incB : E → N) (c : E → L → N)
    (edgeItem incItem : E → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hβ : β * (1 + ε) < ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    (1 - β) * ((Finset.univ.filter (fun e => ∃ σ, (1 - β) * I.M ≤ m (c e σ))).card : ℝ) ≤
        ∑ e, x (edgeB e) (edgeItem e) * I.highestOther m (edgeB e) (edgeItem e) ∧
      ∑ e, x (edgeB e) (edgeItem e) * I.highestOther m (edgeB e) (edgeItem e) ≤
        ((Finset.univ.filter (fun e => ∃ σ, 1 + δ < m (c e σ))).card : ℝ) +
          Fintype.card E * ((1 + δ) / I.M) := by
  sorry

end AutobidInapprox
