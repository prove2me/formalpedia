-- Prove2me | Theorems.hex_80.hex_35.Thm_StudentTeacher976_Adaptivity_joint_search_characterizes_payload_refutation
-- name    : StudentTeacher976.Adaptivity.joint_search_characterizes_payload_refutation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T19:33:47.218187+00:00
-- url     : https://prove2.me/theorems/8035a7b9-2ed4-5a50-9798-6928cf22e476
-- title:
--   Refuting a payload presentation is the product of old refutation search and task search
-- statement:
--   Let $P$ be a level-$i$ faithful presentation of a total search relation $R$, and let $T(x,w)$ be a total task with same-level deterministic oracle decidable graph and answer-length bound $b(|x|)$. Write $p$ for the reply-width polynomial of $P$.
--
--   There is one faithful presentation $Q$ of $R$ with reply width $p+2b$, such that for every candidate map $a$, the following factorization holds both for uniform computation and for polynomial advice:
--
--   $$
--   \operatorname{Ref}^{\mathcal C}_{Q}(a)
--   \quad\Longleftrightarrow\quad
--   \operatorname{Ref}^{\mathcal C}_{P}(a)\ \land\
--   \operatorname{Sel}^{\mathcal C}_{T},
--   \qquad
--   \mathcal C\in\{\mathrm{FP}^{\Sigma_i^p},\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\}.
--   $$
--
--   Here $\operatorname{Ref}^{\mathcal C}_{P}(a)$ means that there is one function in $\mathcal C$ producing, on every input $x$, an exact-width reply refuting $a(x)$ under $P$. The selector assertion means that one function in the same class outputs a permitted answer of $T$ on every input.
--
--   The presentation $Q$ is chosen before the candidate map and works for both computational classes. The map $a$ appears only in the correctness requirement and need not be computable. Polynomial advice is one polynomially bounded word shared by all inputs of each original length.
--
--   This is a factorization of refutation-search complexity for the task-payload construction. It supplies neither factor automatically and makes no claim that an arbitrary faithful presentation has an efficient refuter.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6 faithful refutable presentations and total bounded search; Definition1.2 p7 teacher replies as computational inputs; Theorem1.4 p7 polynomial advice. Derived search-product factorization for a presentation adjoining an independent total-search payload, generalizing the constant-relation refutation-encoding equivalence.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.joint_search_characterizes_payload_refutation (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (T : SearchRelation) (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ w,T x w) (b : Polynomial ℕ)
    (hbound : ∀ x w,T x w → w.length≤b.eval x.length) :
    ∃ Q : RefutablePresentation i R,Q.refutationLength=P.refutationLength+2*b ∧
      ∀ candidate : Word → Word,
      ((∃ F : Word → Word,InFP i F ∧ ∀ x,(F x).length=Q.refutationLength.eval x.length ∧
          ¬Q.test x (candidate x) (F x)) ↔
        (∃ A : Word → Word,InFP i A ∧ ∀ x,(A x).length=P.refutationLength.eval x.length ∧
          ¬P.test x (candidate x) (A x)) ∧
        (∃ B : Word → Word,InFP i B ∧ ∀ x,T x (B x))) ∧
      ((∃ F : Word → Word,InFPAdvice i F ∧ ∀ x,(F x).length=Q.refutationLength.eval x.length ∧
          ¬Q.test x (candidate x) (F x)) ↔
        (∃ A : Word → Word,InFPAdvice i A ∧ ∀ x,(A x).length=P.refutationLength.eval x.length ∧
          ¬P.test x (candidate x) (A x)) ∧
        (∃ B : Word → Word,InFPAdvice i B ∧ ∀ x,T x (B x))) := by sorry
