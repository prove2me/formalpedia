-- Prove2me | Theorems.hex_67.hex_bd.Thm_AutobidInapprox_signal_poa_tight
-- name    : AutobidInapprox.signal_poa_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:07:46.460913+00:00
-- url     : https://prove2.me/theorems/67bdc59a-1a0d-5e40-9345-4919417b66e7
-- title:
--   The $2-\gamma$ price of anarchy bound under signal reserves is tight
-- statement:
--   After Theorem 3.19 (p. 18) the paper writes: "With only reserve prices set to approximate signals per Definition 3.16, Balseiro et al. [2021] established a weaker $2-\gamma$ PoA bound. This leaves an interesting gap for future research." [signal_poa](p2m:theorem/fb109bc1-f49a-579c-85b8-a89149f69eaa) proves that bound; this lemma shows it is tight. The price of anarchy under signal reserves is exactly $2-\gamma$, so the gap the paper mentions is between the hardness threshold $2/(1+\gamma)$ of Theorem 3.19 and the price of anarchy.
--
--   For every $\gamma\in[0,1)$ and every $\varepsilon\in(0,1-\gamma]$ there is an autobidding instance with the following properties:
--
--   1. two autobidders $A,B$ and two items, with values $v_{A1}=1$, $v_{A2}=\varepsilon$, $v_{B1}=0$, $v_{B2}=1-\gamma$;
--   2. no item reserve prices, and $\gamma$-approximate signals used as reserve prices: $\mathrm{sig}_{A1}=\gamma$, $\mathrm{sig}_{A2}=\gamma\varepsilon$, $\mathrm{sig}_{B1}=0$, $\mathrm{sig}_{B2}=\gamma(1-\gamma)$;
--   3. multiplier bound $M=(1-\gamma)/\varepsilon$;
--   4. a fully allocated autobidding equilibrium with $m_A=M$, $m_B=1$, in which $A$ wins both items;
--   5. that equilibrium has welfare and optimum
--   $$\mathrm{LWel}(\boldsymbol x)=1+\varepsilon,\qquad\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)=2-\gamma.$$
--
--   $A$ pays its reserve $\gamma$ for item $1$. Its surplus $1-\gamma$ then buys all of item $2$ at $B$'s bid $1-\gamma$, although $A$ values item $2$ only at $\varepsilon$. As $\varepsilon\to0$ the ratio $(2-\gamma)/(1+\varepsilon)$ tends to $2-\gamma$. For $\gamma=0$ this recovers [poa_two_tight](p2m:theorem/272d05ae-56de-5762-a3c4-b33efb87a138).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.4, p. 18 (after Theorem 3.19): the 2 - gamma PoA bound of Balseiro et al. 2021 and 'This leaves an interesting gap for future research'

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
noncomputable section
open Classical

namespace AutobidInapprox
/-- **The `2 − γ` price of anarchy bound under signal reserves is tight** (arXiv:2602.09110v1,
Section 3.4, p. 18: "With only reserve prices set to approximate signals per Definition 3.16,
Balseiro et al. [2021] established a weaker `2 − γ` PoA bound"). For every `γ ∈ [0, 1)` and every
`ε ∈ (0, 1 − γ]` there is an instance with two autobidders and two items, no item reserve prices
and γ-approximate signals as reserve prices, with a fully allocated autobidding equilibrium of
welfare `1 + ε`, while the optimal welfare is `2 − γ`. -/
theorem signal_poa_tight (γ ε : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε) (hεγ : ε ≤ 1 - γ) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ j, ∑ i, x i j = 1) ∧ I.welfare x = 1 + ε ∧ I.optAllocWelfare = 2 - γ := by
  sorry
end AutobidInapprox
