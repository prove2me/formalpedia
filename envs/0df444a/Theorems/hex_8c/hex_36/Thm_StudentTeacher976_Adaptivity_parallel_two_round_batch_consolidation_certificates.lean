-- Prove2me | Theorems.hex_8c.hex_36.Thm_StudentTeacher976_Adaptivity_parallel_two_round_batch_consolidation_certificates
-- name    : StudentTeacher976.Adaptivity.parallel_two_round_batch_consolidation_certificates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:12:54.686603+00:00
-- url     : https://prove2.me/theorems/8c367660-1bee-5ea2-9275-3ec4d5a7db09
-- title:
--   Uniform batch consolidation gives individual two-round certificates
-- statement:
--   Let $P$ present a level-$i$ total refutable relation $R$, and let $f$ be a uniform two-round winning student with polynomial-time query function $q$. On every legal prefix at rounds zero and one, assume that $f$ outputs exactly $Q(x)=q(\max\{1,|x|\})$ candidates. Suppose a fixed uniform oracle function $M$ consolidates any correctly sized batch that contains a valid answer:
--
--   $$|B|=Q(x)\ \land\ \exists j<Q(x)\;R(x,B_j)\quad\Longrightarrow\quad
--   R(x,M(\langle x,\langle B\rangle\rangle)).$$
--
--   There exist a polynomial $c$, a uniform oracle word function $D$, and a predicate $V$ with canonical triple language in $\Delta_{i+1}^p$ such that
--
--   $$D(x)=M(\langle x,\langle f(x,0,\varnothing)\rangle\rangle),$$
--
--   $$V(x,y,z)\Longrightarrow R(x,y),$$
--
--   and
--
--   $$\neg R(x,D(x))\Longrightarrow\exists y\;\exists z\in\{0,1\}^{c(|x|)}\;V(x,y,z).$$
--
--   These are individual-answer conditional certificates obtained from a simultaneous batch. The merger hypothesis describes the source's use of candidate consolidation: a procedure may combine witnesses across positions without selecting a valid original batch member. This hypothesis is explicit and is not claimed for arbitrary search relations. The certificate width is measured in the original input length, and empty inputs and zero refutation widths are retained. The full StudentShape answer-bound and terminal-rejection clauses are unnecessary.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p.20, normalization and consolidation of polynomially many candidate witness tuples; Definition 1.2 p.7 simultaneous queries. Derived two-round interface with the validity-preserving uniform merger made an explicit hypothesis, applicable beyond the source witness-tuple example.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.parallel_two_round_batch_consolidation_certificates (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<2 →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length)
    (hwin : StudentWins P (fun _ => 2) q f)
    (M : Word → Word) (hM : InFP i M)
    (hmerge : ∀ (x : Word) (B : List Word),B.length=resource q x.length →
      (∃ j,j<resource q x.length ∧ R x (B.getD j [])) → R x (M (tup [x,tup B]))) :
    ∃ (c : Polynomial ℕ) (D : Word → Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
      (∀ x,D x=M (tup [x,tup (f x 0 [])])) ∧
      (∀ x y z,V x y z → R x y) ∧
      (∀ x,¬R x (D x) → ∃ y z,z.length=c.eval x.length ∧ V x y z) := by sorry
