-- Prove2me | Theorems.hex_72.hex_8b.Thm_AutobidInapprox_gadget_welfare_completeness_approx
-- name    : AutobidInapprox.gadget_welfare_completeness_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:03:22.584327+00:00
-- url     : https://prove2.me/theorems/728bf6b6-1b98-5569-b333-29ce34e813fd
-- title:
--   Edge-gadget welfare completeness under $\beta$-approximate equilibria (Theorem 3.14)
-- statement:
--   This is the completeness half of the welfare reduction behind Theorem 3.14 on the edge gadgets, stated for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). It corresponds to the welfare lower bound $\mathrm{LWel}\ge(1+\epsilon)|E|+(1-2\epsilon)\sum_e\bigvee_\sigma(m_{e,\sigma}=M)$ of Section 3.2. "High" means a multiplier $\ge(1-\beta)M$.
--
--   Let $L$ be a label-cover instance with left vertices $U$, right vertices $V$, alphabet $\Sigma$, edges $E$ (edge $e$ joins $u_e$ and $v_e$) and projections $\Pi_e$. Let $f_1:U\to\Sigma$ and $f_2:V\to\Sigma$ be a labeling satisfying **every** edge, i.e. $\Pi_e(f_1(u_e))=f_2(v_e)$ for all $e\in E$.
--
--   Consider an autobidding instance with maximum multiplier $M$ that contains:
--
--   1. for every edge $e$, an edge gadget (Tables 4 and 5) with edge autobidder $E_e$, edge item $e$, incumbent item $\iota_e$ and label autobidders $c_{e,\sigma}$;
--   2. label autobidders $\ell_1(u,\sigma)$ and $\ell_2(v,\sigma)$.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium. Assume $\epsilon>0$, $\beta\ge0$, $\beta(1+\epsilon)<\epsilon$, $1+\beta<M$ and $\beta+(1+\epsilon)/M<1$. Suppose that:
--
--   1. the labels chosen by $(f_1,f_2)$ are high: $m_{\ell_1(u,f_1(u))}\ge(1-\beta)M$ and $m_{\ell_2(v,f_2(v))}\ge(1-\beta)M$;
--   2. every AND gadget with two high inputs has a high output: if $m_{\ell_1(u_e,\sigma)}$ and $m_{\ell_2(v_e,\Pi_e(\sigma))}$ are high, then so is $m_{c_{e,\sigma}}$.
--
--   Then the total value collected on the edge items $e$ and the incumbent edge items $\iota_e$ together satisfies
--
--   $$
--   \sum_{e\in E}\Big(\sum_i x_{i,e}v_{i,e}+\sum_i x_{i,\iota_e}v_{i,\iota_e}\Big)\ \ge\ (1+\epsilon)|E|+\Big(1-\frac{\epsilon+2\beta}{1-\beta-(1+\epsilon)/M}\Big)|E|.
--   $$
--
--   For small $\epsilon,\beta$ and large $M$, this is about $(2+\epsilon)|E|$. By the [gadget welfare soundness bound](p2m:theorem/062521cd-bdd6-5b64-8302-0130520e69cb), a soundness instance collects only about $(1+\epsilon+\delta_{\mathrm{LC}})|E|$ on the same items. The ratio of the two tends to $2$, the threshold of Theorem 3.14.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, welfare lower bound after (9) (p. 16), Lemma 3.13, Theorem 3.14; Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Gadget welfare completeness under approximate equilibria** (arXiv:2602.09110v1, the welfare
lower bound `LWel ≥ (1 + ε)|E| + (1 − 2ε) Σ_e ⋁_σ (m_{e,σ} = M)` after (9), p. 16, with Lemma 3.13
and Theorem 3.14; Definition 2.5 and Remark 2.7). In the setting of `completeness_approx` (a
labeling satisfying every edge, whose labels are high, and AND gadgets that pass two high inputs),
the total value collected on the edge items and the incumbent edge items together is at least
`(1 + ε)|E| + (1 − (ε + 2β)/(1 − β − (1 + ε)/M)) |E|`. -/
theorem gadget_welfare_completeness_approx {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (f₁ : Fin L.a → Fin L.s) (f₂ : Fin L.b → Fin L.s) (hsat : L.numSat f₁ f₂ = L.m)
    (I : Instance N S) (ε β : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M)
    (hM2 : β + (1 + ε) / I.M < 1)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hf₁ : ∀ u, (1 - β) * I.M ≤ m (ℓ₁ u (f₁ u)))
    (hf₂ : ∀ v, (1 - β) * I.M ≤ m (ℓ₂ v (f₂ v)))
    (hAND : ∀ e σ, (1 - β) * I.M ≤ m (ℓ₁ (L.edge e).1 σ) →
      (1 - β) * I.M ≤ m (ℓ₂ (L.edge e).2 (L.proj e σ)) → (1 - β) * I.M ≤ m (c e σ)) :
    (1 + ε) * L.m + (1 - (ε + 2 * β) / (1 - β - (1 + ε) / I.M)) * L.m ≤
      ∑ e, (∑ i, x i (edgeItem e) * I.val i (edgeItem e) +
        ∑ i, x i (incItem e) * I.val i (incItem e)) := by
  sorry

end AutobidInapprox
