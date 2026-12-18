-- Prove2me | Theorems.hex_99.hex_27.Thm_ScreeningTollsDamages_waitlist_reduction
-- name    : ScreeningTollsDamages.waitlist_reduction
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:59.902293+00:00
-- url     : https://prove2.me/theorems/99271659-4622-5cd1-92d2-7eb9950412a0
-- title:
--   Appendix B (23) — free re-entry waitlist options are exactly reduced-form quality/toll options; the waitlist problem is the baseline problem
-- statement:
--   Let $\rho > 0$. (a) For $c \ge 0$, $t \ge 0$, $p \in (0,1]$ the value $V$ of the waitlist option $(c,t,p)$ with free re-entry satisfies $V = -c + p e^{-\rho t} v + (1-p) e^{-\rho t} V$, this equation has the unique solution $V = (-c + p e^{-\rho t} v)/(1 - (1-p)e^{-\rho t}) = x v - \tilde c$ (23) with $x \in [0,1]$ and $\tilde c \ge 0$, and the discounted toll stream equals $\tilde c$. (b) Conversely, every $(x, \tilde c) \in (0,1] \times \mathbb R_+$ is implemented by $p = 1$, $t = -(1/\rho)\log x \ge 0$, $c = \tilde c$. (c) For any type distribution on $[0,1]^2$ and any $\gamma$, the reduced form of a feasible stationary waitlist mechanism is a feasible baseline mechanism with the same utility from every report and the same objective, and every feasible baseline mechanism is matched by a feasible waitlist mechanism with the same utilities and objective (options with $x = 0$ become the outside option); tolls are discounted to initial entry at rate $\rho$.
--
--   Differences from the source:
--   - encoding: V_A(a; c, t, p), the expected discounted utility at the moment of choosing the option; 'the designer's problem reduces to the baseline direct mechanism' → V defined as the expected discounted value Σₙ ((1−p)e^{−ρt})ⁿ(−c + p e^{−ρt} v) of the free re-entry process; the reduction stated as two transfers between feasible waitlist and baseline direct mechanisms preserving utilities and the objective; reason: the series is the value the recursion on p. 37 describes; the transfers state that the two problems have the same feasible utility profiles and objective values (the revelation principle of Appendix A justifies direct mechanisms)
--   - reading: the case x = 0 corresponds to the outside option → in the converse transfer a baseline option with x = 0 is replaced by the outside option; reason: by (IR) such an option has toll 0 and utility 0, so utility and objective are unchanged and supply use weakly falls
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Appendix B, equation (23), pp. 37-38

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_79.hex_a5.Def_ScreeningTollsDamages_WaitMech

open MeasureTheory

namespace ScreeningTollsDamages

open Mechanism

/-- **Appendix B reduced-form waitlist equivalence** (arXiv:2508.04456v6, Appendix B, equation (23),
pp. 37-38). With free re-entry and discount rate `ρ > 0`, the value of a waitlist option `(c, t, p)`
with `p > 0` solves `V = −c + p e^{−ρt} a + (1 − p) e^{−ρt} V`, so
`V_A(a; c, t, p) = (−c + p e^{−ρt} a)/(1 − (1 − p) e^{−ρt}) = x a − c̃` (23) with
`x = p e^{−ρt}/(1 − (1 − p) e^{−ρt}) ∈ [0, 1]` and `c̃ = c/(1 − (1 − p) e^{−ρt}) ∈ ℝ₊` (good `B`
is analogous). Conversely any `(x, c̃) ∈ (0, 1] × ℝ₊` is implemented by `p = 1`,
`t = −(1/ρ) log x`, `c = c̃`; `x = 0` corresponds to the outside option. Using this reduced form,
the designer's problem reduces to the baseline direct mechanism, provided toll payments are
discounted back to initial entry at the same rate `ρ` as utility.

**Formalization Note** `V` is the expected discounted value of the free re-entry process
(`waitValue`) and the discounted toll stream is `waitToll` (it equals `c̃`). The reduction is
stated for direct mechanisms on `[0, 1]²` under a type distribution `μ` and any `γ`: the reduced
form of a feasible waitlist mechanism is a feasible baseline mechanism with the same utility from
every report and the same objective, and every feasible baseline mechanism is matched by a
feasible waitlist mechanism with the same utilities and objective (options with `x = 0` become the
outside option). -/
theorem waitlist_reduction (ρ : ℝ) (hρ : 0 < ρ) :
    (∀ v c t p : ℝ, 0 ≤ c → 0 ≤ t → 0 < p → p ≤ 1 →
      waitValue ρ v c t p = -c + p * Real.exp (-ρ * t) * v + (1 - p) * Real.exp (-ρ * t) * waitValue ρ v c t p ∧
      (∀ V : ℝ, V = -c + p * Real.exp (-ρ * t) * v + (1 - p) * Real.exp (-ρ * t) * V →
        V = (-c + p * Real.exp (-ρ * t) * v) / (1 - (1 - p) * Real.exp (-ρ * t))) ∧
      waitValue ρ v c t p = (-c + p * Real.exp (-ρ * t) * v) / (1 - (1 - p) * Real.exp (-ρ * t)) ∧
      waitValue ρ v c t p = redX ρ t p * v - redC ρ c t p ∧
      redX ρ t p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ redC ρ c t p ∧ waitToll ρ c t p = redC ρ c t p) ∧
    (∀ x c' : ℝ, 0 < x → x ≤ 1 → 0 ≤ c' →
      0 ≤ -(1 / ρ) * Real.log x ∧ redX ρ (-(1 / ρ) * Real.log x) 1 = x ∧
        redC ρ c' (-(1 / ρ) * Real.log x) 1 = c') ∧
    (∀ (μ : Measure (ℝ × ℝ)), IsTypeDist (typeSquare 1) μ → ∀ (sA sB γ : ℝ),
      (∀ W : WaitMech, W.Feasible ρ μ sA sB →
        (W.reduce ρ).Feasible (typeSquare 1) μ sA sB ∧
          (∀ p ∈ typeSquare 1, ∀ q ∈ typeSquare 1, (W.reduce ρ).util p q = W.util ρ p q) ∧
          wObjective μ (fun _ => 1) γ (W.reduce ρ) = W.objective ρ μ γ) ∧
      ∀ M : Mechanism, M.Feasible (typeSquare 1) μ sA sB →
        ∃ W : WaitMech, W.Feasible ρ μ sA sB ∧
          (∀ p ∈ typeSquare 1, W.util ρ p p = M.util p p) ∧
          W.objective ρ μ γ = wObjective μ (fun _ => 1) γ M) := by sorry

end ScreeningTollsDamages
