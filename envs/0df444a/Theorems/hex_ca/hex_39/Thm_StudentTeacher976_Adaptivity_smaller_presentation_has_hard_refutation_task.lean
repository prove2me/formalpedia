-- Prove2me | Theorems.hex_ca.hex_39.Thm_StudentTeacher976_Adaptivity_smaller_presentation_has_hard_refutation_task
-- name    : StudentTeacher976.Adaptivity.smaller_presentation_has_hard_refutation_task
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:47:22.525682+00:00
-- url     : https://prove2.me/theorems/ca390d83-ec10-52e2-b724-4619abd4307f
-- title:
--   A smaller-round presentation induces a hard total refutation task
-- statement:
--   Fix a hierarchy level $i$, assume $\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}$, and let $r,q$ satisfy the source's admissibility conditions. There is a total search relation $R$ with a faithful presentation $P$ and a uniform winning student using $r+1$ rounds and one query.
--
--   For every faithful presentation $Q$ of this same $R$ with a uniform winning student using $r$ rounds and $q$ queries, there is a total search relation $U(s,v)$ and polynomial $b$ such that its encoded graph is in $\Delta_{i+1}^p$, all its answers have length at most $b(|s|)$, and
--
--   $$\text{no }\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\text{ function selects an answer to }U\text{ on every input.}$$
--
--   The task is tied to converting counterexamples for these particular presentations. If $z$ has the prescribed $P$-refutation length and fails $P$'s test on $(x,y)$, then
--
--   $$U(\langle x,y,z\rangle,v)\Longrightarrow |v|=p_Q(|x|)\ \text{and}\ \neg\varphi_Q(x,y,v).$$
--
--   The smaller-round presentation is an explicit conditional premise. The conclusion identifies the hard total search task it would induce; it neither asserts that such a presentation exists nor excludes it without a further search-selector hypothesis. Advice consists of one polynomially bounded word per input length for one fixed oracle machine, including on malformed task inputs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Theorem 1.4 p.7 and canonical witness-tuple/advice argument in §3.1 pp.19–21. Derived conditional consequence: combine the presented advised lower bound and faithful refutation translation with total completion of the known-counterexample promise. The source does not assert an unconditional selector or arbitrary-presentation normalization.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.smaller_presentation_has_hard_refutation_task (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q) :
    ∃ (R : SearchRelation) (P : RefutablePresentation i R),
      (∃ g : Student, UniformStudent i g ∧
        StudentShape P (fun m => r m+1) (fun _ => 1) g ∧
        StudentWins P (fun m => r m+1) (fun _ => 1) g) ∧
      ∀ Q : RefutablePresentation i R,
        (∃ g : Student, UniformStudent i g ∧ StudentShape Q r q g ∧ StudentWins Q r q g) →
        ∃ (U : SearchRelation) (b : Polynomial ℕ),
          {s | ∃ x y,s=tup [x,y] ∧ U x y}∈Delta i ∧
          (∀ s,∃ v,U s v) ∧
          (∀ s v,U s v → v.length ≤ b.eval s.length) ∧
          (¬∃ F : Word → Word,InFPAdvice i F ∧ ∀ s,U s (F s)) ∧
          (∀ x y z v : Word,z.length=P.refutationLength.eval x.length →
            ¬P.test x y z → U (tup [x,y,z]) v →
            v.length=Q.refutationLength.eval x.length ∧ ¬Q.test x y v) := by sorry
