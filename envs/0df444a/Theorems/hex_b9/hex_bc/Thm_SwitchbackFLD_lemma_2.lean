-- Prove2me | Theorems.hex_b9.hex_bc.Thm_SwitchbackFLD_lemma_2
-- name    : SwitchbackFLD.lemma_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:53:09.943574+00:00
-- url     : https://prove2.me/theorems/b9bcc3b7-2846-53b3-b1c4-ae65e12675e6
-- title:
--   Lemma 2 — for δ ∈ (0,1) the threshold rule holds up to ±Kδ with K = Γ max{V, p̄}/(1 − Γ)²
-- statement:
--   **Lemma 2.** Suppose Assumptions 1 and 5 hold. Take a switchback design with prices in $[0,\bar p]$ (sorted decreasingly) and probabilities $q_i>0$ summing to $1$. Take $\Gamma<1$ and a buyer with value $v\in[0,V]$, patience $\gamma\in[0,\Gamma)$ and any post-experiment belief. Put $K=\Gamma\max\{V,\bar p\}/(1-\Gamma)^2$. Then at every ongoing experimental history with current price $p_t$, and for every $\delta\in(0,1)$:
--   $$v\ge p_t+B(p_t)+K\delta\ \Longrightarrow\ \text{the buyer buys},\qquad v<p_t+B(p_t)-K\delta\ \Longrightarrow\ \text{the buyer waits}.$$
--   $B$ is the buyer's own option value of waiting. $K$ depends only on $\Gamma,V,\bar p$, not on the buyer, the history or $\delta$, which also gives the lemma's existence claim.
--
--   Differences from the source:
--   - encoding: B(p) = γ/(1−γ) Q(p)E(p) with E(p) = E[p − P | P ≤ p] → B(p) = γ/(1−γ) Σ_i q_i (p − p(i))^+; reason: Q(p)E(p) = E[(p − P)^+] (p. 15); the product form needs no convention when Q(p) = 0
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Lemma 2, p. 16

import Mathlib
import Definitions.hex_40.hex_e0.Def_SwitchbackFLD_BuyerModel

namespace SwitchbackFLD

/-- **Lemma 2** (Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with
Forward-Looking Demand, arXiv:2410.14904v2, Lemma 2, p. 16). Suppose Assumptions 1 and 5 hold.
There is a constant `K < ∞`, independent of the buyer, public history, and ending probability,
such that at every ongoing experimental history and for every `δ ∈ (0, 1)`,
`v ≥ p_t + B(p_t) + Kδ ⟹` the buyer buys, and `v < p_t + B(p_t) − Kδ ⟹` the buyer waits.
One may take `K = Γ max{V, p̄}/(1 − Γ)²`.

**Formalization Note.** The design's `K + 1` prices lie in `[0, p̄]`, sorted decreasingly, with
probabilities `q i > 0` summing to `1`. Assumption 1: `Γ < 1` and the buyer's patience
`γ ∈ [0, Γ)`; values lie in `[0, V]`. The post-experiment belief `b` is arbitrary (Assumption 5,
p. 14). The constant is stated explicitly, `Kc = Γ max{V, p̄}/(1 − Γ)²`; it depends on `Γ, V, p̄`
only, not on the buyer `(v, γ, b)`, the history `ι` or `δ`, which gives the existence clause.
`B` is the buyer's own option value `optionValue S q γ`. -/
theorem lemma_2 {K : ℕ} (S q : Fin (K + 1) → ℝ) (V pbar Γ : ℝ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ pbar) (hSanti : StrictAnti S) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hΓ : Γ < 1) (v γ : ℝ) (hv : 0 ≤ v ∧ v ≤ V) (hγ : 0 ≤ γ ∧ γ < Γ)
    (b : PostBelief) (δ : ℝ) (hδ : 0 < δ ∧ δ < 1) {n : ℕ} (ι : Fin (n + 1) → Fin (K + 1)) :
    (S (ι (Fin.last n)) + optionValue S q γ (S (ι (Fin.last n))) +
          Γ * max V pbar / (1 - Γ) ^ 2 * δ ≤ v →
        Buys S q δ v γ b (expHist S ι)) ∧
      (v < S (ι (Fin.last n)) + optionValue S q γ (S (ι (Fin.last n))) -
          Γ * max V pbar / (1 - Γ) ^ 2 * δ →
        ¬ Buys S q δ v γ b (expHist S ι)) := by sorry

end SwitchbackFLD
