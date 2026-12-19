-- Prove2me | Theorems.hex_c8.hex_6e.Thm_AutobidInapprox_signal_poa_cap_tight
-- name    : AutobidInapprox.signal_poa_cap_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:33:19.133794+00:00
-- url     : https://prove2.me/theorems/c86e9afe-bc60-5624-8e1f-a017c8b86d4e
-- title:
--   The bound $\frac{2M-1-\gamma M}{M-\gamma}$ under $\gamma$-signal reserves and cap $M$ is tight
-- statement:
--   For every multiplier cap $M\ge1$ and every signal accuracy $\gamma\in[0,1)$ there is an instance with two autobidders and two items, multiplier cap $M$, and no item reserve prices. The values are
--
--   $$
--   v=\begin{pmatrix} 1-\gamma & M-1\\ M(1-\gamma) & 0\end{pmatrix}\qquad(\text{rows: autobidders, columns: items}),
--   $$
--
--   and the reserve prices are the $\gamma$-approximate signals $\mathrm{sig}_{ij}=\gamma v_{ij}$ (Definition 3.16). This instance has an autobidding equilibrium $(m,x)$ in which every item is fully allocated and
--
--   $$
--   \mathrm{LWel}(x)=M-\gamma,\qquad \sup_{x^*}\mathrm{LWel}(x^*)=2M-1-\gamma M .
--   $$
--
--   Hence the bound $(M-\gamma)\,\mathrm{OPT}\le(2M-1-\gamma M)\,\mathrm{LWel}(x)$ for $\gamma$-signal reserves under cap $M$ holds with equality. The price of anarchy of this setting is therefore exactly $\frac{2M-1-\gamma M}{M-\gamma}$. With $\gamma=0$ this recovers the tight bound $2-1/M$. Letting $M\to\infty$ recovers the tightness of the bound $2-\gamma$ of Balseiro et al. [2021].
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 3.16 and the PoA discussion of Section 3.4 (pp. 17-18); multiplier cap of Definition 2.1 (p. 8)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The bound `(2M − 1 − γM)/(M − γ)` under γ-signal reserves and cap `M` is tight**
(Definition 3.16 and the PoA discussion of arXiv:2602.09110v1, Section 3.4, pp. 17-18, with the
multiplier cap of Definition 2.1, p. 8). For every `M ≥ 1` and `γ ∈ [0, 1)` there is an instance
with two autobidders and two items, multiplier cap `M`, no item reserve prices and γ-approximate
signals as reserve prices, having a fully allocated autobidding equilibrium of liquid welfare
`M − γ` while the optimal welfare is `2M − 1 − γM`. -/
theorem signal_poa_cap_tight (M γ : ℝ) (hM : 1 ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ j, ∑ i, x i j = 1) ∧ I.welfare x = M - γ ∧
      I.optAllocWelfare = 2 * M - 1 - γ * M := by
  sorry
end AutobidInapprox
