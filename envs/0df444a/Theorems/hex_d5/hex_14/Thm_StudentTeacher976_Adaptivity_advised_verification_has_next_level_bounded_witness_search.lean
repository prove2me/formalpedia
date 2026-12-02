-- Prove2me | Theorems.hex_d5.hex_14.Thm_StudentTeacher976_Adaptivity_advised_verification_has_next_level_bounded_witness_search
-- name    : StudentTeacher976.Adaptivity.advised_verification_has_next_level_bounded_witness_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T13:46:57.582776+00:00
-- url     : https://prove2.me/theorems/d5148dc8-9700-5d2a-b42c-d13dc9563bca
-- title:
--   Advised verification admits next-level advised bounded witness search
-- statement:
--   Fix $i\ge0$, a binary relation $W(x,w)$, and a polynomial $b\in\mathbb N[X]$. Suppose its canonical pair graph is decidable at the original oracle level with polynomial advice:
--
--   $$\{\langle x,w\rangle:W(x,w)\}\in\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   There are word functions
--
--   $$D,G\in\mathrm{FP}^{\Sigma_{i+1}^p}/\mathrm{poly}$$
--
--   such that, on every input $x$,
--
--   $$|G(x)|=b(|x|),$$
--
--   $$D(x)_0=1\quad\Longleftrightarrow\quad
--   \exists w\in\{0,1\}^{b(|x|)}\ W(x,w),$$
--
--   $$D(x)_0=1\quad\Longrightarrow\quad W(x,G(x)).$$
--
--   The first output bit defaults to false for an empty output. No totality or witness-existence premise is imposed. Each resulting function has one fixed globally clocked oracle program and one polynomially bounded advice word for each original input length. Advice cannot depend on the particular input or candidate.
--
--   This is the advised-verification extension of bounded witness detection and search with one additional oracle level. Exact witness widths keep the verifier's pair-input advice index shared across all candidates. The additional oracle level is retained; this theorem does not provide an original-level refutation translator.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 exact padded witness/refutation lengths, §3.1 pp20–21 one fixed oracle simulation with length-uniform polynomial advice and bounded witness checks. Derived operational advice extension of bounded existential witness search; the same search/decision construction is used in the mission supporting result from Arora–Barak, Computational Complexity, January2007 web draft, §2.5 Theorem2.19, printedp2.17 (PDF55), https://theory.cs.princeton.edu/complexity/book.pdf. The conditional detector and the retained additional oracle level are explicit.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_verification_has_next_level_bounded_witness_search (i : ℕ) (W : Word→Word→Prop)
    (hW : {s | ∃ x w,s=tup [x,w] ∧ W x w}∈DeltaPoly i) (b : Polynomial ℕ) :
    ∃ D G : Word→Word,InFPAdvice (i+1) D ∧ InFPAdvice (i+1) G ∧
      ∀ x,(G x).length=b.eval x.length ∧
        ((D x).headD false=true ↔ ∃ w : Word,w.length=b.eval x.length ∧ W x w) ∧
        ((D x).headD false=true → W x (G x)) := by sorry
