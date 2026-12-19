-- Prove2me | Theorems.hex_86.hex_0f.Thm_AutobidInapprox_incumbent_welfare_sum_approx
-- name    : AutobidInapprox.incumbent_welfare_sum_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:40:24.819566+00:00
-- url     : https://prove2.me/theorems/860ff215-2885-5c29-9097-e0cf137057a8
-- title:
--   Total incumbent welfare under $\beta$-approximate equilibria (bound (9) summed over edges)
-- statement:
--   This is bound (9), together with the completeness bound before Theorem 3.14, summed over all edges. It is stated for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7), with robust notions of satisfied and violated edges.
--
--   Let $E$ be a finite set of edges, and suppose the instance contains, for every $e\in E$, an edge gadget (Tables 4 and 5):
--
--   - an edge autobidder values its edge item at $1+\epsilon$ and its incumbent item at $(1+\epsilon)/M$;
--   - an incumbent autobidder values the incumbent item at $1$;
--   - the autobidders with multipliers $m_{e,\sigma}$ value the edge item at $1/M$.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium, where
--
--   $$
--   0\le\beta,\quad \beta(1+\epsilon)<\epsilon,\quad 1+\beta<M,\quad \beta+\tfrac{1+\epsilon}M<1,\quad \delta\ge0,\quad (1+\beta)(1+\delta)<(1+\epsilon)M .
--   $$
--
--   Write $W_e=\sum_ix_{i,\mathrm{inc}_e}v_{i,\mathrm{inc}_e}$ for the welfare of the incumbent item of edge $e$, and set
--
--   $$
--   w_{\mathrm{hi}}=1-\frac{\epsilon+2\beta}{1-\beta-\frac{1+\epsilon}M},\qquad
--   w_{\mathrm{lo}}=1-\min\Big\{1,(1-\beta)^2\Big(\frac{1+\epsilon}{1+\beta}-\frac{1+\delta}M\Big)\Big\}+\frac{1+\epsilon}M .
--   $$
--
--   Then
--
--   $$
--   w_{\mathrm{hi}}\cdot\big|\{e:\exists\sigma,\ m_{e,\sigma}\ge(1-\beta)M\}\big|\ \le\ \sum_{e\in E}W_e\ \le\ \big|\{e:\exists\sigma,\ m_{e,\sigma}>1+\delta\}\big|+|E|\,w_{\mathrm{lo}} .
--   $$
--
--   For small $\epsilon,\beta$ and large $M$, $w_{\mathrm{hi}}\approx1$ and $w_{\mathrm{lo}}\approx0$. So the incumbent welfare essentially counts the satisfied edges, which is the welfare gap of the reduction for Theorem 3.14.
--
--   **Formalization Note** The per-edge statement is [the robust incumbent welfare lemma](p2m:theorem/335a9c3a-751e-524d-9db0-0fb48e329c41).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, bound (9) and the completeness bound before Theorem 3.14 (p. 16), Lemma 3.13, Tables 4-5; Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Total incumbent welfare under approximate equilibria** (arXiv:2602.09110v1, bound (9) and
the completeness bound before Theorem 3.14, p. 16, with Lemma 3.13; Definition 2.5 and
Remark 2.7). Let an instance contain one edge gadget (Tables 4 and 5) for every edge `e` of a finite
set `E`, and let `(m, x)` be a `β`-approximate autobidding equilibrium with `0 ≤ β`,
`β(1 + ε) < ε`, `1 + β < M`, `β + (1 + ε)/M < 1`, `δ ≥ 0` and `(1 + β)(1 + δ) < (1 + ε) M`. Let
`W_e` be the welfare of the incumbent item of edge `e`. Then `Σ_e W_e` is at least
`(1 − (ε + 2β)/(1 − β − (1+ε)/M))` times the number of edges having a label with
`m_{e,σ} ≥ (1 − β) M`, and at most the number of edges having a label with `m_{e,σ} > 1 + δ` plus
`|E| (1 − min{1, (1−β)²((1+ε)/(1+β) − (1+δ)/M)} + (1+ε)/M)`. -/
theorem incumbent_welfare_sum_approx {N S L E : Type} [Fintype N] [Fintype S] [Fintype E]
    (I : Instance N S) (ε β δ : ℝ) (edgeB incB : E → N) (c : E → L → N)
    (edgeItem incItem : E → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M)
    (hM2 : β + (1 + ε) / I.M < 1) (hδ : 0 ≤ δ) (hMδ : (1 + β) * (1 + δ) < (1 + ε) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    (1 - (ε + 2 * β) / (1 - β - (1 + ε) / I.M)) *
        ((Finset.univ.filter (fun e => ∃ σ, (1 - β) * I.M ≤ m (c e σ))).card : ℝ) ≤
        ∑ e, ∑ i, x i (incItem e) * I.val i (incItem e) ∧
      ∑ e, ∑ i, x i (incItem e) * I.val i (incItem e) ≤
        ((Finset.univ.filter (fun e => ∃ σ, 1 + δ < m (c e σ))).card : ℝ) +
          Fintype.card E * (1 - min 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / I.M)) +
            (1 + ε) / I.M) := by
  sorry

end AutobidInapprox
