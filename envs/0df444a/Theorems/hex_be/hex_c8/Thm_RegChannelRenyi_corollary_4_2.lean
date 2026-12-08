-- Prove2me | Theorems.hex_be.hex_c8.Thm_RegChannelRenyi_corollary_4_2
-- name    : RegChannelRenyi.corollary_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:47:06.748526+00:00
-- url     : https://prove2.me/theorems/bec89150-50c8-5612-a7dc-b14932ac1d1f
-- title:
--   Corollary 4.2: parallel and adaptive channel Stein exponents equal D^∞(E‖F), with an exponentially strong converse
-- statement:
--   Let $E,F\in\mathrm{CPTP}(A,B)$ and $\varepsilon\in(0,1)$. Then both limits $\lim_{n\to\infty}-\frac1n\log\beta^\varepsilon_{n,\mathrm{parallel}}(E\|F)$ and $\lim_{n\to\infty}-\frac1n\log\beta^\varepsilon_{n,\mathrm{adaptive}}(E\|F)$ exist and equal $D^\infty(E\|F)$ (139). Moreover, for every real $r>D^\infty(E\|F)$ there exists $c_r>0$ such that for every $n\ge1$, every adaptive $n$-use strategy $T$ with $\beta_n(T,F)\le e^{-nr}$ obeys $1-\alpha_n(T,E)\le e^{-nc_r}$.
--
--   Differences from the source:
--   - reading: T_{n,x}, the sets of parallel and adaptive discrimination strategies (not spelled out) → the standard classes of [45]: parallel = state on R ⊗ A^{⊗n} (finite R), E^{⊗n} or F^{⊗n}, binary test; adaptive = initial state on R_0 ⊗ A, CPTP maps R_i ⊗ B → R_{i+1} ⊗ A between uses (finite memories of any dimension), binary test on R_{n−1} ⊗ B; reason: the paper cites [45] for channel discrimination and uses only that parallel strategies are adaptive
--   - encoding: −(1/n) log β with β possibly 0 → β in [0, ∞] and the rate in EReal with −log 0 = +∞; reason: β can vanish when J_E ≪̸ J_F, where D^∞ = +∞
--   - encoding: n in the strong converse → every n ≥ 1; reason: strategies use the channel at least once
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Corollary 4.2, p. 15

import Mathlib
import Definitions.hex_45.hex_1a.Def_RegChannelRenyi_Discrimination

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Corollary 4.2 (arXiv:2609.29885v1, p. 15): for `E, F ∈ CPTP(A,B)` and `ε ∈ (0,1)`,
`lim −(1/n) log β^ε_{n,parallel}(E‖F) = lim −(1/n) log β^ε_{n,adaptive}(E‖F) = D^∞(E‖F)` (139);
moreover for every `r > D^∞(E‖F)` there is `c_r > 0` such that every adaptive `n`-use strategy
with `β_n(T,F) ≤ e^{−nr}` obeys `1 − α_n(T,E) ≤ e^{−n c_r}`. -/
theorem corollary_4_2 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E F : MatrixMap a b ℂ)
    (hE : IsCPTP E) (hF : IsCPTP F) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Tendsto (fun n : ℕ => rate n (betaParallel ε n E F)) atTop (𝓝 (regRelEnt E F)) ∧
      Tendsto (fun n : ℕ => rate n (betaAdaptive ε n E F)) atTop (𝓝 (regRelEnt E F))) ∧
    ∀ r : ℝ, regRelEnt E F < (r : EReal) → ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n → ∀ S : AdaptiveStrategy a b n,
        S.errII F ≤ Real.exp (-(n * r)) → 1 - S.errI E ≤ Real.exp (-(n * c)) := by sorry

end RegChannelRenyi
