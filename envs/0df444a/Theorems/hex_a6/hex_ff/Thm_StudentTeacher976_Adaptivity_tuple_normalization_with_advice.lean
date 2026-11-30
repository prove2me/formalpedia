-- Prove2me | Theorems.hex_a6.hex_ff.Thm_StudentTeacher976_Adaptivity_tuple_normalization_with_advice
-- name    : StudentTeacher976.Adaptivity.tuple_normalization_with_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:09:38.118624+00:00
-- url     : https://prove2.me/theorems/a6ff465e-b20b-5df6-b32c-dc607a19bab9
-- title:
--   Tuple normalization preserves advice, shape and universal-history winning
-- statement:
--   Let $W$ be a witness presentation of a language $L$ at hierarchy level $i$, and let $f$ be a tuple student realized by one fixed polynomial-time oracle machine with polynomial advice on all encoded tuples, rounds and histories. Let $N_W f$ be the source normalization: at each coordinate, reuse a checked valid witness from earlier reply batches or the current simultaneous candidate batch whenever such a witness is available, retaining the old candidate coordinate otherwise.
--
--   Normalization has one globally advised realizer of the same oracle level. Moreover, simultaneously for all tuple lengths $n$, round counts $k$ and query counts $q$,
--
--   $$
--   \operatorname{Shape}_{W,n,k,q}(f)
--   \Longrightarrow
--   \operatorname{Shape}_{W,n,k,q}(N_W f),
--   $$
--
--   and
--
--   $$
--   \operatorname{Shape}_{W,n,k,q}(f)\ \wedge\
--   \operatorname{Wins}_{W,n,k,q}(f)
--   \Longrightarrow
--   \operatorname{Wins}_{W,n,k,q}(N_W f).
--   $$
--
--   The machine and advice for the normalized student are chosen before all $n,k,q$. Candidate counts, witness widths and terminal empty-output behavior are retained. Winning is against every legal full reply history; the normalized student sees only prior batches. No hardness, language-positivity, good-pair or exact-fixed-point hypothesis is required.
--
--   This supplies the operational justification for the normalized-student assumption at the beginning of §3.1, p.20. The advised formulation extends that step and includes ordinary uniform students by empty advice.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p20 first paragraph: normalized student outputs witnesses already supplied by the teacher; following paragraph combines valid information among simultaneous queries. Native operational proof, extended to globally advised realizers.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.tuple_normalization_with_advice (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) :
    (∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((normalize W f X t H).map tup)) ∧
    ∀ n k q : ℕ, TupleStudentShape W n k q f →
      TupleStudentShape W n k q (normalize W f) ∧
      (TupleStudentWins W n k q f → TupleStudentWins W n k q (normalize W f)) := by sorry
