-- Prove2me | Theorems.hex_61.hex_c1.Thm_StudentTeacher976_Adaptivity_uniform_normalized_single_query_simulation
-- name    : StudentTeacher976.Adaptivity.uniform_normalized_single_query_simulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:54:51.021263+00:00
-- url     : https://prove2.me/theorems/61c18141-15af-5410-a6e3-eeb25f8a48d1
-- title:
--   Uniform one-query simulation of the normalized tuple game at every raw length
-- statement:
--   Let $W$ be a bounded witness presentation at hierarchy level $i$. Let $f$ be one uniform $\mathrm{FP}^{\Sigma_i^p}$ tuple student, and let $q$ be an admissible polynomial-time positive query-budget function.
--
--   There is one uniform $\mathrm{FP}^{\Sigma_i^p}$ tuple student $g$, chosen before all input sizes, with the following property. For every input-word length $n$ and tuple size and round budget $k$, if $f$ has the prescribed $(n,k,q(nk))$ shape and its normalization wins that game on all legal complete histories, then
--
--   $$
--   \begin{gathered}
--   g\text{ has the prescribed }(n,k,1)\text{ shape},\\
--   \operatorname{normalize}_W(g)\text{ wins the }(n,k,1)\text{ game},\\
--   \operatorname{Trace}_{W,g,1}(X,t)
--   =\operatorname{Trace}_{W,f,q(nk)}(X,t)
--   \quad(\operatorname{TupleShape}_{n,k}(X),\ t\le k).
--   \end{gathered}
--   $$
--
--   The resource convention uses $q(\max\{1,nk\})$ when the raw block length is zero, as in the published resource interface. No round-function condition is needed for this simulation.
--
--   The uniform quantifier is outside all size and round parameters. The trace equality includes each entire actual fixed-teacher reply. The result uses the source's witness-tuple predicate and does not translate a student for an unrelated faithful presentation of its underlying search relation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p.20, normalization to retain all received witnesses and the fixed teacher sending the same reply to all simultaneous queries; Section3 p.19 for raw length m=nk. Derived uniform implementation of the semantic single-query simulation for this witness-tuple game.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_normalized_single_query_simulation {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (hf : UniformTupleStudent i f) (q : ℕ→ℕ) (hq : AdmissibleQueries q) :
    ∃g : TupleStudent,UniformTupleStudent i g ∧
      ∀n k,TupleStudentShape W n k (resource q (n*k)) f →
        TupleStudentWins W n k (resource q (n*k)) (normalize W f) →
        TupleStudentShape W n k 1 g ∧ TupleStudentWins W n k 1 (normalize W g) ∧
        ∀X,TupleShape n k X → ∀t,t≤k → fixedTrace W g 1 X t=fixedTrace W f (resource q (n*k)) X t := by sorry
