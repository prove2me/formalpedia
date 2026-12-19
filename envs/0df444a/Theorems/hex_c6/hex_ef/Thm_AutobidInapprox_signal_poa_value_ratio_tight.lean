-- Prove2me | Theorems.hex_c6.hex_ef.Thm_AutobidInapprox_signal_poa_value_ratio_tight
-- name    : AutobidInapprox.signal_poa_value_ratio_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:45:29.124399+00:00
-- url     : https://prove2.me/theorems/c6ef0bf5-e7ff-5e68-ae83-ba48dd704df1
-- title:
--   The signal value-ratio PoA bound is tight
-- statement:
--   For all real numbers $1\le\rho\le M$ and $0\le\gamma<1$, there is an instance with two autobidders and two items, multiplier cap $M$, no item reserve prices, and reserve prices set to $\gamma$-approximate signals (Definition 3.16), such that:
--
--   1. on every item the values are within a factor $\rho$ of every positive value: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$;
--   2. it has a fully allocated autobidding equilibrium $(m,x)$ with liquid welfare $\mathrm{LWel}(x)=\rho-\gamma$;
--   3. the optimal welfare is $\sup_{x^*}\mathrm{LWel}(x^*)=2\rho-1-\gamma\rho$.
--
--   The instance has values $v_1=(1-\gamma,\;\rho-1)$ and $v_2=(\rho(1-\gamma),\;0)$, signals equal to $\gamma$ times the values, and multipliers $(\rho,1)$.
--
--   Every fully allocated equilibrium under $\gamma$-signals, on an instance with per-item value ratio $\rho$, satisfies $(\rho-\gamma)\mathrm{OPT}\le(2\rho-1-\gamma\rho)\mathrm{LWel}$. This example shows that bound is attained.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Definition 3.16 (p. 17) and the PoA discussion of Section 3.4 (p. 18)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The signal value-ratio bound `(2ρ − 1 − γρ)/(ρ − γ)` is tight** (Definition 3.16,
arXiv:2602.09110v1, p. 17, and the PoA discussion of Section 3.4, p. 18, with the multipliers of
Definition 2.1, p. 8). For all `1 ≤ ρ ≤ M` and `γ ∈ [0, 1)` there is an instance with two
autobidders and two items, multiplier cap `M`, no item reserve prices and γ-approximate signals as
reserve prices, whose values on every item are within a factor `ρ` of every positive value, having a
fully allocated autobidding equilibrium of liquid welfare `ρ − γ` while the optimal welfare is
`2ρ − 1 − γρ`. -/
theorem signal_poa_value_ratio_tight (M ρ γ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      I.welfare x = ρ - γ ∧
      I.optAllocWelfare = 2 * ρ - 1 - γ * ρ := by
  sorry

end AutobidInapprox
