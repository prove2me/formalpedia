-- Prove2me | Theorems.hex_a8.hex_e0.Thm_StudentTeacher976_Adaptivity_presented_separation_under_advised_translation
-- name    : StudentTeacher976.Adaptivity.presented_separation_under_advised_translation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:51:49.729605+00:00
-- url     : https://prove2.me/theorems/a8e0e402-9597-5521-a0cc-b438662d2417
-- title:
--   The presented separation persists under advised refutation translations
-- statement:
--   Fix $i\ge0$ and assume $\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}$. Let $r,q$ satisfy the mission's complete admissibility conditions.
--
--   There are one total search relation $R$ and one faithful presentation $P$, chosen before all alternative presentations, such that $P$ has a uniform winning student with $r+1$ rounds and one query per round, and the following transport obstruction holds. If another faithful presentation $Q$ of the same $R$ has a uniform winning student with resources $(r,q)$, then there is no globally advised polynomial-time refutation map $\psi$ from $P$ to $Q$ satisfying the exact reply widths and
--
--   $$
--   Q(x,y,\psi(x,y,z))\Longrightarrow P(x,y,z)
--   $$
--
--   on every legal $P$ reply.
--
--   Equivalently, the canonical source lower bound excludes every lower-resource $Q$ game reachable through such an advised refutation translator. All hierarchy levels, the source's exact resource counts and all admissible round/query functions are retained.
--
--   This transports the verified fixed-presentation separation of §3.1 along explicitly supplied computational refutation maps. It does not assert that a map exists for every faithful presentation, and consequently does not itself prove the assigned noninclusion of underlying-relation classes.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Theorem1.4 p7 and §3.1 pp19–21 canonical witness-tuple game and advice construction. Derived transport extension of the verified fixed-presentation lower bound, using an explicit advised refutation translator; not an assertion of arbitrary-presentation equivalence.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.presented_separation_under_advised_translation (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q) :
    ∃ (R : SearchRelation) (P : RefutablePresentation i R),
      (∃ g : Student, UniformStudent i g ∧
        StudentShape P (fun m => r m+1) (fun _ => 1) g ∧
        StudentWins P (fun m => r m+1) (fun _ => 1) g) ∧
      ∀ Q : RefutablePresentation i R,
        (∃ g : Student, UniformStudent i g ∧ StudentShape Q r q g ∧ StudentWins Q r q g) →
        ¬ ∃ ψ : Word → Word → Word → Word,
          (∃ F : Word → Word, InFPAdvice i F ∧
            ∀ x y z, F (tup [x,y,z]) = ψ x y z) ∧
          (∀ x y z : Word, z.length=P.refutationLength.eval x.length →
            (ψ x y z).length=Q.refutationLength.eval x.length) ∧
          ∀ x y z : Word, z.length=P.refutationLength.eval x.length →
            Q.test x y (ψ x y z) → P.test x y z := by sorry
