-- Prove2me | Theorems.hex_d2.hex_98.Thm_AutobidInapprox_signal_poa_lower
-- name    : AutobidInapprox.signal_poa_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:03:21.284915+00:00
-- url     : https://prove2.me/theorems/d298c303-95df-5441-9825-1ef06ef9940f
-- title:
--   Price of anarchy at least $2/(1+\gamma)$ under signal reserve prices
-- statement:
--   After Theorem 3.19 (p. 18) the paper notes: "With only reserve prices set to approximate signals per Definition 3.16, Balseiro et al. [2021] established a weaker $2-\gamma$ PoA bound. This leaves an interesting gap for future research." Theorem 3.19 shows that approximating the welfare-optimal equilibrium within $2/(1+\gamma+\epsilon)$ is NP-hard. This lemma shows that $2/(1+\gamma)$ is also a lower bound on the price of anarchy itself under signal reserves.
--
--   For every $\gamma\in(0,1]$ there is an autobidding instance with the following properties:
--
--   1. two autobidders $A,B$ and two items, with values $v_{A1}=1$, $v_{A2}=\gamma$, $v_{B1}=0$, $v_{B2}=1$;
--   2. no item reserve prices, and $\gamma$-approximate signals used as reserve prices: $\mathrm{sig}_{A1}=\gamma$, $\mathrm{sig}_{A2}=\gamma^2$, $\mathrm{sig}_{B1}=0$, $\mathrm{sig}_{B2}=\gamma$;
--   3. multiplier bound $M=1/\gamma$;
--   4. a fully allocated autobidding equilibrium with $m_A=M$, $m_B=1$, in which $A$ wins both items;
--   5. that equilibrium has welfare and optimum
--   $$\mathrm{LWel}(\boldsymbol x)=1+\gamma,\qquad\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)=2.$$
--
--   $A$ pays only its reserve $\gamma$ for item $1$. The remaining surplus $1-\gamma$ lets it tie with $B$ at bid $1$ on item $2$ and take that item, paying $1$ for a value of $\gamma$. Hence the price of anarchy under signal reserves lies between $2/(1+\gamma)$ and $2-\gamma$ ([signal_poa](p2m:theorem/fb109bc1-f49a-579c-85b8-a89149f69eaa)). For $\gamma\to0$ this recovers the tightness of Proposition 2.6 ([poa_two_tight](p2m:theorem/272d05ae-56de-5762-a3c4-b33efb87a138)).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.4, p. 18: Theorem 3.19 (threshold 2/(1+gamma+eps)) and the remark on the 2-gamma PoA bound of Balseiro et al. 2021 ('This leaves an interesting gap for future research')

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Price of anarchy at least `2/(1+γ)` under reserve prices set to γ-approximate signals**
(arXiv:2602.09110v1, Section 3.4, p. 18: Theorem 3.19's threshold `2/(1+γ+ε)` and the gap between
it and the `2 − γ` PoA bound of Balseiro et al. 2021). For every `γ ∈ (0, 1]` there is an instance
with two autobidders and two items, no item reserve prices and γ-approximate signals as reserve
prices, with a fully allocated autobidding equilibrium of welfare `1 + γ`, while the optimal welfare
is `2`. -/
theorem signal_poa_lower (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ j, ∑ i, x i j = 1) ∧ I.welfare x = 1 + γ ∧ I.optAllocWelfare = 2 := by
  sorry
end AutobidInapprox
