-- Prove2me | Theorems.hex_97.hex_6b.Thm_StudentTeacher976_Adaptivity_advised_oracle_batch_filter
-- name    : StudentTeacher976.Adaptivity.advised_oracle_batch_filter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:35:13.994095+00:00
-- url     : https://prove2.me/theorems/976b42e0-5319-54b0-a471-c3c8869dc9bc
-- title:
--   Stable filtering with original-length polynomial advice
-- statement:
--   For every level $i$ and advised word function $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$, there exists an advised same-level function $G$ such that every supplied list $\ell$ satisfies
--
--   $$G(\langle\ell\rangle)=\bigl\langle[w\in\ell:\operatorname{head}_{\mathrm{false}}(F(w))=\mathrm{true}]\bigr\rangle.$$
--
--   This is stable filtering: order, repetitions and empty words are retained. List entries may have different lengths. The output function has one fixed oracle program, one global polynomial clock and one polynomially bounded advice word depending only on the original encoded list length. This implements the finite candidate-verification step used in witness normalization and the advice-based simulation procedure.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 normalized student retains verified supplied witnesses and p21 Algorithm1 checks supplied witnesses and simulated outputs; Theorem1.4 p7 advice decision class. Operational stable finite filtering in the advised implementation.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_oracle_batch_filter (i : ℕ) (F : Word → Word) (hF : InFPAdvice i F) :
    ∃ G : Word → Word, InFPAdvice i G ∧ ∀ l : List Word,
      G (tup l) = tup (l.filter fun w => (F w).headD false) := by sorry
