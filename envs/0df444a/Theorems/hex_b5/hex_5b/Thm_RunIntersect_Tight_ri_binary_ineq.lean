-- Prove2me | Theorems.hex_b5.hex_5b.Thm_RunIntersect_Tight_ri_binary_ineq
-- name    : RunIntersect.Tight.ri_binary_ineq
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T09:12:24.774571+00:00
-- url     : https://prove2.me/theorems/b55b9d42-8b0a-5c7e-94ed-b37398f4c648
-- title:
--   Binary running intersection inequality
-- statement:
--   For 0/1 values x on e0 and a running intersection ordering A_0..A_{m-1} of nonempty subsets of e0 with u_k in N(A_k): -sum_{N_k nonempty} x_{u_k} + sum_{v not covered} x_v + sum_k prod_{A_k} x - prod_{e0} x <= c + |uncovered| - 1, c = number of k with N_k empty.
-- source:
--   child lemma of RunIntersect.Tight.proposition_1

import Mathlib
import Definitions.hex_6f.hex_83.Def_RunIntersect_Tight_Setting
set_option autoImplicit false
open RunIntersect.Tight

theorem RunIntersect.Tight.ri_binary_ineq {α : Type*} [DecidableEq α] (e0 : Finset α)
    (l : List (Finset α)) (hsub : ∀ A ∈ l, A ⊆ e0) (hne : ∀ A ∈ l, A.Nonempty) (hri : IsRIOrder l)
    (u : ℕ → α) (hu : ∀ k < l.length, (Nset l k).Nonempty → u k ∈ Nset l k)
    (x : α → ℝ) (hx : ∀ v ∈ e0, x v = 0 ∨ x v = 1) :
    -(∑ k ∈ (Finset.range l.length).filter (fun k => (Nset l k).Nonempty), x (u k)) +
      (∑ v ∈ e0 \ prefixUnion l l.length, x v) +
      (∑ k ∈ Finset.range l.length, ∏ v ∈ l.getD k ∅, x v) - ∏ v ∈ e0, x v ≤
    (((Finset.range l.length).filter (fun k => Nset l k = ∅)).card : ℝ) +
      ((e0 \ prefixUnion l l.length).card : ℝ) - 1 := by sorry
