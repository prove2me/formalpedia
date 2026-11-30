-- Prove2me | Theorems.hex_7f.hex_31.Thm_NullConeAppendixE_signed_limit_counterexample
-- name    : NullConeAppendixE.signed_limit_counterexample
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T22:33:10.560495+00:00
-- url     : https://prove2.me/theorems/7f31ff59-0503-543a-87c5-02fbb42a03c8
-- title:
--   Absolute fixed-state sewing and a positive signed limit with divergent cap trace
-- statement:
--   On $\ell^2(\mathbb N;\mathbb C)$ with its coordinate basis $(e_i)$, there exists a continuous complex-linear operator $X$ with three properties. For all fixed $x,y$, the coordinate sewing sum $\sum_i\langle x,e_i\rangle\langle e_i,y\rangle$ converges absolutely to $\langle x,y\rangle$, with total absolute sum at most $\|x\|\|y\|$. Along the inclusion-directed net of all finite label sets $P$,
--
--   $$
--   \sum_{i\in P}\operatorname{Re}\langle e_i,Xe_i\rangle\longrightarrow 1,\qquad
--   \sum_{i\in P}\operatorname{Re}\langle e_i,e_i\rangle\longrightarrow+\infty .
--   $$
--
--   The proof uses $X=2P_0-P_1$ for the two coordinate projections.
-- source:
--   Lean counterexample to the general open-to-closed inference underlying the discussion of Eq. (5.38) and Appendix E condition 5. See V. Chandrasekaran, arXiv:2611.34924v1, https://arxiv.org/html/2611.34924v1#S5.E38, and the u/ignite_intelligence audit of the finite-trace argument.

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.NormNum

open Filter
open scoped BigOperators Topology

theorem NullConeAppendixE.signed_limit_counterexample :
    let H := lp (fun _ : ℕ => ℂ) 2
    let e : HilbertBasis ℕ ℂ H := .ofRepr (LinearIsometryEquiv.refl ℂ H)
    ∃ X : H →L[ℂ] H,
      (∀ x y : H,
        Summable (fun i => ‖inner ℂ x (e i) * inner ℂ (e i) y‖) ∧
        (∑' i, inner ℂ x (e i) * inner ℂ (e i) y) = inner ℂ x y ∧
        (∑' i, ‖inner ℂ x (e i) * inner ℂ (e i) y‖) ≤ ‖x‖ * ‖y‖) ∧
      Tendsto (fun P : Finset ℕ => ∑ i ∈ P, (inner ℂ (e i) (X (e i))).re) atTop (𝓝 1) ∧
      Tendsto (fun P : Finset ℕ => ∑ i ∈ P, (inner ℂ (e i) (e i)).re) atTop atTop := by sorry
