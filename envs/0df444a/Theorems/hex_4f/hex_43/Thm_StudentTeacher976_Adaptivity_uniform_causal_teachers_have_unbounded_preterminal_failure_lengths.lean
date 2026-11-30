-- Prove2me | Theorems.hex_4f.hex_43.Thm_StudentTeacher976_Adaptivity_uniform_causal_teachers_have_unbounded_preterminal_failure_lengths
-- name    : StudentTeacher976.Adaptivity.uniform_causal_teachers_have_unbounded_preterminal_failure_lengths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:43:50.738842+00:00
-- url     : https://prove2.me/theorems/4f436639-95ce-5d67-aa8c-fa3ef67591d3
-- title:
--   Uniform teacher-contract failures before first passage occur at unbounded lengths
-- statement:
--   Let $P$ be a refutable presentation of a total search relation $R$ at hierarchy level $i$, and assume that $R$ has no uniform same-level selector. Fix polynomial-time round and query functions, a uniform student of the prescribed shape that wins against every complete legal history, and a causal teacher with a uniform same-level oracle realizer.
--
--   Call an input good when the teacher supplies one exact-width reply per current candidate and is pointwise honest at every actual round whose earlier candidate–reply tests all failed. Both contracts are imposed only through the first passing round.
--
--   Contract failures before or at first passage occur at arbitrarily large positive input lengths:
--
--   $$\forall N\;\exists x:\qquad 0<|x|,\quad N\le |x|,\quad x\text{ is not good}.$$
--
--   Failures confined to rounds after an earlier passing query do not count. No number of failures at a common length is asserted under the uniform selector-hardness premise. This is an obstruction to an explicitly efficient honest teacher; it does not restrict the unrestricted teachers in the definition of the search-relation class or establish the selector-hardness premise.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 uniform winning games; Section3.1 pp20–21 terminal handling and simulation through success; AppendixA pp39–40 sufficiently large lengths. Derived uniform teacher obstruction combining selector extraction through first passage with finite-input repair. Uniform selector nonexistence is an explicit premise.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_causal_teachers_have_unbounded_preterminal_failure_lengths (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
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
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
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
