-- Prove2me | Theorems.hex_7b.hex_eb.Thm_StudentTeacher976_Adaptivity_uniform_realization_of_fixed_tuple_game
-- name    : StudentTeacher976.Adaptivity.uniform_realization_of_fixed_tuple_game
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:12:07.893129+00:00
-- url     : https://prove2.me/theorems/7bebde9f-4e98-515e-ba87-84b7fd6182e0
-- title:
--   Uniform realization of one fixed finite tuple game
-- statement:
--   Fix a hierarchy level $i$, a witness presentation $W$, an input-word length $n$, a tuple width and round budget $k$, and a parallel-query count $q$. Let $f$ be any tuple-valued candidate function, with no computational hypothesis.
--
--   There is a uniform $\mathrm{FP}^{\Sigma_i^p}$ tuple candidate function $g$ that agrees with $f$ throughout this fixed finite game:
--
--   $$
--   g(X,t,H)=f(X,t,H)
--   $$
--
--   whenever $X$ is a $k$-tuple of $n$-bit words, $t<k$, and $H$ consists of exactly $t$ legal batches of $q$ refutations. A legal refutation has an index below $k$ and a full $k$-tuple of strings of the exact witness width prescribed by $W$ at length $n$. Moreover,
--
--   $$
--   t\ge k\quad\Longrightarrow\quad g(X,t,H)=[].
--   $$
--
--   One fixed polynomial-time oracle program implements $g$ on all structured input encodings. The program and its clock may depend on the fixed game parameters and the finitely many values of $f$ in this game; they are chosen before any tuple, round or history is supplied to that program.
--
--   This finite-realization principle lets a fixed-parameter combinatorial argument use an existing uniform-student theorem for a candidate function with advice, or without any computational bound. It preserves all legal histories of the fixed game, rather than just one teacher trajectory. It does not provide one implementing program simultaneously agreeing with an arbitrary $f$ as the fixed parameters vary.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p20, finite n-bit setting and complete operational setup of Claim3.1; Definition1.2 p7 for one uniform encoded student. Derived finite-realization bridge for reusing Claim3.1 at fixed parameters, not a source claim of one global uniform implementation of an arbitrary student.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_realization_of_fixed_tuple_game (i : ℕ) {L : Language} (W : WitnessPresentation i L)
    (n k q : ℕ) (f : TupleStudent) :
    ∃ g : TupleStudent, UniformTupleStudent i g ∧
      (∀ X t H, TupleShape n k X → t<k → TupleHistoryShape W n k q t H →
        g X t H=f X t H) ∧
      ∀ X t H, k≤t → g X t H=[] := by sorry
