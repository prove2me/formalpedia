-- Prove2me | Theorems.hex_92.hex_c7.Thm_StudentTeacher976_Adaptivity_efficient_default_certified_refinement_resources
-- name    : StudentTeacher976.Adaptivity.efficient_default_certified_refinement_resources
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:52:33.767198+00:00
-- url     : https://prove2.me/theorems/92c7f244-fa26-5687-a7df-3da355c96143
-- title:
--   Certified replacements for an efficient default answer
-- statement:
--   Let $R$ be a total polynomially bounded search relation with a refutable presentation at hierarchy level $i$. Let $D\in\mathrm{FP}^{\Sigma_i^p}$ be a default-answer function. Suppose a predicate $V$, decidable in $\Delta_{i+1}^p$, and a polynomial $c$ satisfy
--
--   $$
--   \begin{aligned}
--   |v|=c(|x|)\ \wedge\ V(x,y,v)&\ \Longrightarrow\ R(x,y),\\
--   \neg R(x,D(x))&\ \Longrightarrow\ \exists y,v\quad |v|=c(|x|)\ \wedge\ V(x,y,v).
--   \end{aligned}
--   $$
--
--   Thus certificates soundly identify valid answers and need exist only where the efficient default answer is invalid.
--
--   Let $r,q$ be polynomial-time length functions whose effective resource counts are positive at every length. Suppose at least two rounds are available at all sufficiently large lengths. Then
--
--   $$
--   R\in\mathrm{ST}^{\Sigma_i^p}[r,q].
--   $$
--
--   The conclusion uses a faithful presentation of the same underlying relation and keeps the raw input and its exact resource values. It generalizes the certified-replacement construction from an empty default to any efficient default, as needed to compare such constructions with uniform students' first queries. The source's length-one convention is used on the empty input.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions 1.1–1.2 pp.6–7. Derived generalization of conditional_certified_refinement_resources (bf7b83f5-b6a8-4d6a-a3a1-8f3beee17f44): the default may be any FP^(Sigma_i) function. This generalization is not asserted in the source.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.efficient_default_certified_refinement_resources {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (c : Polynomial ℕ) (V : Word → Word → Word → Prop) (D : Word → Word)
    (heff : {s | ∃ x y z, s = tup [x,y,z] ∧ V x y z} ∈ Delta i)
    (hD : InFP i D)
    (hsound : ∀ x y v, v.length = c.eval x.length → V x y v → R x y)
    (hconditional : ∀ x, ¬ R x (D x) → ∃ y v, v.length = c.eval x.length ∧ V x y v)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hrpos : ∀ n, 1 ≤ resource r n) (hqpos : ∀ n, 1 ≤ resource q n)
    (hevent : ∃ N : ℕ, ∀ n, N ≤ n → 2 ≤ resource r n) : R ∈ ST i r q := by sorry
