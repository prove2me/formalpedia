-- Prove2me | Theorems.hex_8a.hex_28.Thm_InfoCausalityGW_lemma_A1
-- name    : InfoCausalityGW.lemma_A1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:55.659669+00:00
-- url     : https://prove2.me/theorems/8a288a3a-081a-5ca0-8c69-80cc74e647ad
-- title:
--   Lemma A1 — fine-grained measurements on an elementary boxworld system are {c_x δ_{a|x}}
-- statement:
--   Up to splitting proportional outcomes, every fine-grained measurement $\{e_k\}_{k\in K}$ ($K$ finite) on an elementary boxworld system has the form $\{c_x\delta_{a|x}\}_{x,a}$ with $c_x\ge0$, $\sum_xc_x=1$ (A6): there are $c$, labels $k\mapsto(a_k,x_k)$ and weights $t_k\ge0$ with $e_k=t_k\delta_{a_k|x_k}$ on every state and $\sum_{k:(a_k,x_k)=(a,x)}t_k=c_x$ for all $(a,x)$.
--
--   Differences from the source:
--   - encoding: "up to splitting proportional outcomes" → each outcome k is t_k δ_{a_k|x_k} (as a functional on states) and the weights carrying the label (a, x) add up to c_x; reason: this is what splitting proportional outcomes of {c_x δ_{a|x}} means; zero effects get t_k = 0
--   - encoding: an elementary system with inputs [m] and outputs [d] → finite nonempty types I, O; reason: relabelling; a system without inputs or outputs has no states or no measurements
-- source:
--   arXiv:2610.06604v1, Lemma A1, p. 14

import Mathlib
import Definitions.hex_1c.hex_f7.Def_InfoCausalityGW_Boxworld

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Lemma A1** (Elementary fine-grained measurements; arXiv:2610.06604v1, p. 14). Up to
splitting proportional outcomes, every fine-grained measurement on an elementary boxworld system
has the form `{c_x δ_{a|x}}_{x,a}` with `c_x ≥ 0`, `∑_x c_x = 1` (A6): each outcome `k` is
`t_k δ_{a_k|x_k}` (as a functional on states, `t_k ≥ 0`), and the weights of the outcomes carrying
the label `(a, x)` add up to `c_x`. -/
theorem lemma_A1 {I O : Type} [Fintype I] [Fintype O] [Nonempty I] [Nonempty O]
    {K : Type} [Fintype K] (f : K → O × I → ℝ) (hf : IsFineGrained (ElemStates I O) f) :
    ∃ (c : I → ℝ) (lab : K → O × I) (t : K → ℝ),
      (∀ x, 0 ≤ c x) ∧ ∑ x, c x = 1 ∧ (∀ j, 0 ≤ t j) ∧
      (∀ j, ∀ ω ∈ ElemStates I O, pairing (f j) ω = t j * ω (lab j)) ∧
      ∀ a x, ∑ j, (if lab j = (a, x) then t j else 0) = c x := by sorry

end InfoCausalityGW
