-- Prove2me | Theorems.hex_88.hex_43.Thm_StudentTeacher976_Adaptivity_normalized_tuple_sparse_decision
-- name    : StudentTeacher976.Adaptivity.normalized_tuple_sparse_decision
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:47:16.938257+00:00
-- url     : https://prove2.me/theorems/884316ce-f528-4c9c-ba51-b650b3e215de
-- title:
--   Reference simulations decide correctly outside the small residual set
-- statement:
--   Fix a hierarchy level $i$, a language $L$ with bounded witness presentation $W$, and source-admissible round and query functions $r,q$. Let $f$ be one tuple student with an original-level advised realizer on all structured arguments.
--
--   Suppose that for every positive decision-input length $n$ and positive width $k$ satisfying $k=r(\max\{1,nk\})$, the student has the prescribed tuple shape and its source normalization wins in $k$ rounds with $q(\max\{1,nk\})$ parallel queries. Assume one fixed exponent $d$ supplies positive fixed points
--
--   $$
--   \forall n\ge1\ \exists k:\quad 1\le k\le(n+1)^d,\qquad k=r(nk).
--   $$
--
--   There are a total advised function $D\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$, lists $C_n$ of binary words, and one natural-coefficient polynomial $c$ such that
--
--   $$
--   |C_n|\le c(n),\qquad
--   \operatorname{firstbit}D(x)=1\Longrightarrow x\in L,
--   $$
--
--   and
--
--   $$
--   x\notin C_{|x|},\quad x\in L
--   \quad\Longrightarrow\quad \operatorname{firstbit}D(x)=1.
--   $$
--
--   Thus the algorithm has no false positives and decides the language correctly outside a polynomial-size residual at each input length. All lengths, including zero, are included; an empty output has first bit false.
--
--   The advised program is the reference-set simulation from Algorithm1 with the residual set omitted from its reference dictionary. The residual lists may be noncomputable and are specified separately from that program's advice. This isolates the simulation part of the source's decision-advice proof before the finite residual is repaired. The normalized operational game hypotheses remain explicit.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp.20–21: Claim3.1, greedy construction of S_j and U_k, and Algorithm1. Derived intermediate form of that proof: omit U_k from the advised reference dictionary, retain soundness everywhere and completeness outside U_k, then repair the residual separately. Not an arbitrary-presentation normalization theorem.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.normalized_tuple_sparse_decision (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (hstudents : ∀ n k : ℕ, 0 < n → 0 < k → k = resource r (n*k) →
      TupleStudentShape W n k (resource q (n*k)) f ∧
      TupleStudentWins W n k (resource q (n*k)) (normalize W f))
    (hpoints : ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n+1)^d ∧ k = r (n*k)) :
    ∃ (D : Word → Word) (C : ℕ → List Word) (c : Polynomial ℕ),
      InFPAdvice i D ∧ (∀ n,(C n).length≤c.eval n) ∧
      (∀ x : Word,(D x).headD false=true → x∈L) ∧
      ∀ x : Word,x∉C x.length → x∈L → (D x).headD false=true := by sorry
