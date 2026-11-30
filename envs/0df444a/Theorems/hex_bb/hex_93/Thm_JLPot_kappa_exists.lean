-- Prove2me | Theorems.hex_bb.hex_93.Thm_JLPot_kappa_exists
-- name    : JLPot.kappa_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:30.011384+00:00
-- url     : https://prove2.me/theorems/bb938d37-86ce-42b7-8f57-2b26e4af161d
-- title:
--   Calibration function for the $1-1/e^2$ potential
-- statement:
--   There exist functions $\kappa,\kappa':\mathbb R\to\mathbb R$ such that
--
--   1. $\kappa$ is monotone and continuous, $\kappa(0)=0$, $0\le\kappa\le e^{-2}$, and $\kappa(x)=e^{-2}$ for $x\ge 1$;
--   2. $x\mapsto \kappa(x)/x$ is nonincreasing on $(0,\infty)$;
--   3. $\kappa$ has derivative $\kappa'(x)$ at every $x\in(0,1)$, $\kappa'$ is continuous on $[0,1]$ with $0\le\kappa'\le 1$ there;
--   4. for every $x\in[0,1)$,
--   $$\kappa'(x)+2\sqrt{\frac{\kappa(x)}{1-x}}\;\ge\;1 .$$
--
--   An explicit choice is given parametrically for $q\in[1,2]$ by $x=1-q^2e^{2-2q}$, $\kappa=e^{2-2q}(q-1)^2$, extended by $0$ for $x\le0$ and by $e^{-2}$ for $x\ge 1-4e^{-2}$; on the parametrized branch the inequality in (4) is an equality. The function $\Gamma(t,m)=m\,\kappa(t/m)$ is the potential used to prove the Jin–Lu bound $(1-e^{-2})\,\mathbb E[\max_j v_j]\le\mathbb E[\text{welfare}]$.
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761 (main theorem, PoA = 1 - 1/e^2); calibration ODE of our potential-function proof (equivalent to the Jin-Lu worst-case instance)

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework

open MeasureTheory

namespace JLPot

theorem kappa_exists : ∃ κ κ' : ℝ → ℝ, Monotone κ ∧ Continuous κ ∧ κ 0 = 0 ∧
    (∀ x, 0 ≤ κ x ∧ κ x ≤ Real.exp (-2)) ∧ (∀ x, 1 ≤ x → κ x = Real.exp (-2)) ∧
    (∀ x y, 0 < x → x ≤ y → κ y / y ≤ κ x / x) ∧
    (∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt κ (κ' x) x) ∧ ContinuousOn κ' (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ κ' x ∧ κ' x ≤ 1) ∧
    (∀ x ∈ Set.Ico (0:ℝ) 1, 1 ≤ κ' x + 2 * Real.sqrt (κ x / (1 - x))) := by sorry

end JLPot
