-- Prove2me | Theorems.hex_c1.hex_56.Thm_StudentTeacher976_Adaptivity_canonical_raw_student_to_advised_tuple
-- name    : StudentTeacher976.Adaptivity.canonical_raw_student_to_advised_tuple
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:23:38.462849+00:00
-- url     : https://prove2.me/theorems/c1566f58-46aa-4dab-9dfd-e15484e885a5
-- title:
--   Exact-length transfer from the canonical raw game to tuple games
-- statement:
--   Fix a hierarchy level $i$, a witness presentation $W$ of a language $L$, and natural-valued resource functions $r,q$. Let $P$ be a refutable presentation of the auxiliary witness-tuple relation. Require its test to agree pointwise with the source's canonical coordinate-and-witness test and its reply width to be
--
--   $$
--   b_P(m)=m+b_W(m).
--   $$
--
--   Suppose a raw-input student $g$ has one global polynomial-time oracle realizer with polynomial advice, satisfies the prescribed candidate shape, and wins against every legal full reply history for $P$ at resources $(r,q)$.
--
--   Then there is one tuple function $f$, also realized by a single advised oracle program on all structured arguments, such that for every $n,k\ge1$ with
--
--   $$
--   k=r(\max\{1,nk\}),
--   $$
--
--   $f$ has the tuple-student shape at query count $q(\max\{1,nk\})$, and its source normalization wins in $k$ rounds against every legal full tuple-refutation history.
--
--   The machine's tuple encodings are not used to evaluate the resources. The constructed raw search input has length exactly
--
--   $$
--   m=nk.
--   $$
--
--   The adapter itself needs no additional monotonicity or computability assumption on $r,q$: it computes the raw input and encoded replies from its given tuple argument, while its game guarantees are conditional on the stated budget identity. The student's realizer is chosen before all lengths, tuples, rounds and histories.
--
--   This is the raw-to-structured normalization step in §3.1. Its pointwise canonical-test and reply-width hypotheses are explicit. Equality of the underlying binary relations alone does not supply those hypotheses.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 pp19–20: raw search length m=nk, structured tuple student, coordinate/witness refutations and normalization immediately before Claim3.1. Native causal codec and advice-student extension of that fixed-interface transfer, with all canonical-test/width conditions explicit.

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.canonical_raw_student_to_advised_tuple (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (P : RefutablePresentation i (auxiliaryRelation W r))
    (hP : ∀ x y z, P.test x y z ↔ auxiliaryTest W r x y z)
    (href : P.refutationLength = Polynomial.X + W.length)
    (g : Student)
    (hg : ∃ G : Word → Word, InFPAdvice i G ∧
      ∀ (x : Word) (t : ℕ) (H : List (List Word)),
        G (tup [x,List.replicate (t+1) true,tup (H.map tup)]) = tup (g x t H))
    (hshape : StudentShape P r q g) (hwin : StudentWins P r q g) :
    ∃ f : TupleStudent,
      (∃ F : Word → Word, InFPAdvice i F ∧
        ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) ∧
      ∀ n k : ℕ, 0 < n → 0 < k → k = resource r (n*k) →
        TupleStudentShape W n k (resource q (n*k)) f ∧
        TupleStudentWins W n k (resource q (n*k)) (normalize W f) := by sorry
