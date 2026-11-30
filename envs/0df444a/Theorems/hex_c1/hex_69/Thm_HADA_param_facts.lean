-- Prove2me | Theorems.hex_c1.hex_69.Thm_HADA_param_facts
-- name    : HADA.param_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:11:10.146032+00:00
-- url     : https://prove2.me/theorems/c169cdc7-7c45-594f-92a9-b75727ddfaab
-- title:
--   The parameter choices satisfy all requirements
-- statement:
--   For $\alpha,\xi\in(0,1/20]$ and $k\ge1$, the parameters of Sections 3.2–3.3 (number of blocks $p$, threshold $\tau=\alpha/(4p)$, limits $B_e$, budgets $\varepsilon_j$, slack $\delta$, logarithmic term $L$, noise scale $b=\tau/(256L)$, block sizes $n_j$) satisfy: the privacy budget of every block, the sample-size and slack hypotheses of Lemma 3.1 with accuracy $\tau/64$ and failure $\xi/(p+1)$, the noise budget, and the structural conditions of the accuracy theorem.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Sections 3.2–3.3, pp.18 and 24–25

import Mathlib
import Definitions.hex_a2.hex_1e.Def_HADA_Param

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- All the parameter facts used by the main proof. -/
theorem param_facts (α ξ : ℝ) (k : ℕ) (hα0 : 0 < α) (hα : α ≤ 1 / 20) (hξ0 : 0 < ξ)
    (hξ : ξ ≤ 1 / 20) (hk : 1 ≤ k) :
    let prm := mkPrm α ξ k
    2 ≤ prm.p ∧ 0 < prm.τ ∧ 4 * prm.p * prm.τ = α ∧ 0 < prm.γ ∧ prm.γ ≤ prm.τ / 64 ∧
    1 ≤ prm.σ ∧
    (∀ e, e + 1 < prm.p → prm.B e = ⌈32 / ((4 : ℝ) ^ e * prm.τ ^ 2)⌉₊) ∧
    (∀ e, e + 1 < prm.p → prm.B e ≤ prm.Bmax) ∧
    ((2 * prm.p - 1 : ℕ) : ℝ) * (prm.k + 16 / prm.τ ^ 2 + 1) < prm.F ∧
    (∀ j, 1 ≤ prm.n j) ∧
    -- privacy budget of every block
    (∀ j : Fin prm.p, eps0 prm j * Real.sqrt (2 * compCount prm j * Real.log (1 / δOf α ξ)) +
        compCount prm j * eps0 prm j ^ 2 / 2 ≤ epsOf α j) ∧
    -- the hypotheses of `refWeights` for every block, with accuracy `τ/64`, failure `ξ/(p+1)`
    (∀ j : Fin prm.p, 0 ≤ epsOf α j ∧ epsOf α j ≤ 1) ∧
    (∀ j : Fin prm.p, j.val + 1 < prm.p → epsOf α j = 1 / (2 ^ j.val * Real.sqrt prm.p)) ∧
    (∀ j : Fin prm.p, j.val + 1 = prm.p → epsOf α j = prm.τ / 512) ∧
    0 < δOf α ξ ∧ δOf α ξ < 1 ∧ δOf α ξ ≤ prm.τ / 64 * (ξ / (prm.p + 1)) / 64 ∧
    0 < prm.τ / 64 ∧ prm.τ / 64 < 1 ∧ 0 < ξ / (prm.p + 1) ∧ ξ / (prm.p + 1) < 1 ∧
    (∀ j : Fin prm.p, 1024 / (prm.τ / 64) ^ 2 *
        Real.log (8 * ((prm.k : ℝ) + 1) / (ξ / (prm.p + 1))) ≤ prm.n j) ∧
    -- noise budget
    (Fintype.card (Comp prm) : ℝ) * (prm.F + 1) *
        (2 * Real.exp (-((prm.τ / 64) / prm.γ) / prm.σ)) ≤ ξ / (prm.p + 1) := by sorry

end HADA
