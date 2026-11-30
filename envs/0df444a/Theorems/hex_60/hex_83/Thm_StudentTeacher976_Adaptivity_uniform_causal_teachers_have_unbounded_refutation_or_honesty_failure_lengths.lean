-- Prove2me | Theorems.hex_60.hex_83.Thm_StudentTeacher976_Adaptivity_uniform_causal_teachers_have_unbounded_refutation_or_honesty_failure_lengths
-- name    : StudentTeacher976.Adaptivity.uniform_causal_teachers_have_unbounded_refutation_or_honesty_failure_lengths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:30:40.495168+00:00
-- url     : https://prove2.me/theorems/6083cc7d-1b21-50ad-9913-b15c361b1c08
-- title:
--   Uniform refutation legality or first-passage honesty fails at unbounded lengths
-- statement:
--   Let $P$ be a refutable presentation of a total search relation $R$ at hierarchy level $i$, and assume that $R$ has no uniform same-level selector. Fix polynomial-time resource functions, a uniform globally shaped winning student, and a causal teacher with a uniform same-level oracle realizer.
--
--   Call an input good when the teacher supplies one exact-width reply per current candidate in every round whose tests all failed through that round, and every current candidate passing its indexed reply is a valid $R$-answer whenever all earlier tests failed.
--
--   There are bad inputs at arbitrarily large positive lengths:
--
--   $$\forall N\;\exists x:\qquad 0<|x|,\quad N\le |x|,\quad x\text{ is not good}.$$
--
--   Each such input has a legality failure in a fully refuted round or a same-candidate honesty failure at first passage. An illegal shape confined to an honest successful response does not count. No polynomial-count conclusion is asserted under the uniform selector-hardness premise, and no efficient teacher is inferred from presentation faithfulness.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 total search and winning games; Section3.1 pp20–21 terminal handling and simulation through success; AppendixA pp39–40 sufficiently large lengths. Derived uniform obstruction separating legality on fully refuted rounds from indexed honesty at first passage, using finite-input repair and an explicit no-uniform-selector hypothesis.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_causal_teachers_have_unbounded_refutation_or_honesty_failure_lengths (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬ ∃ S : Word → Word,InFP i S ∧ ∀ x,R x (S x))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    let Good : Word → Prop := fun x =>
      (∀ t,t<resource r x.length →
        (∀ s,s≤t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
        ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) ∧
      (∀ t,t<resource r x.length →
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        ∀ j,j<(f x t (H x t)).length →
        P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
          R x ((f x t (H x t)).getD j []))
    ∀ N : ℕ,∃ x : Word,0<x.length ∧ N≤x.length ∧ ¬ Good x := by sorry
