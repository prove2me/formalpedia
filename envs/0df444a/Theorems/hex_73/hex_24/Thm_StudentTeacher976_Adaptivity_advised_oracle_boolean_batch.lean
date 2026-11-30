-- Prove2me | Theorems.hex_73.hex_24.Thm_StudentTeacher976_Adaptivity_advised_oracle_boolean_batch
-- name    : StudentTeacher976.Adaptivity.advised_oracle_boolean_batch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:17:34.860456+00:00
-- url     : https://prove2.me/theorems/7324494c-b342-4c35-936b-955c0f1bc952
-- title:
--   Boolean batch aggregation with length-uniform polynomial advice
-- statement:
--   Fix a hierarchy level $i$ and a string function $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$. Let $b(w)$ denote its first output bit, using false for the empty output. There are advised functions $A,B$ in the same class such that every finite list $\ell$ satisfies
--
--   $$A(\langle\ell\rangle)=[\mathop{\mathrm{OR}}_{w\in\ell}b(w)],\qquad B(\langle\ell\rangle)=[\mathop{\mathrm{AND}}_{w\in\ell}b(w)].$$
--
--   The empty disjunction is false, and the empty conjunction is true. Each output function has one fixed oracle transducer, a global polynomial clock and one polynomially bounded advice word depending only on the length of the complete encoded input list. Individual list entries may have different lengths. Advice is not allowed to depend on the contents of the list. This supplies aggregation for the source's advice-based simulation algorithm; it imposes no bound on the collection of all inputs or replies across runs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p21 Algorithm1 lines2–4 (run supplied game simulations and accept if any produces a valid witness), p20 coordinate verification, Theorem1.4 p7 polynomial-advice class. Operational Boolean aggregation in the advised source procedure, including variable-length list elements.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_oracle_boolean_batch (i : ℕ) (F : Word → Word) (hF : InFPAdvice i F) :
    ∃ A B : Word → Word, InFPAdvice i A ∧ InFPAdvice i B ∧ ∀ l : List Word,
      A (tup l) = [l.any fun w => (F w).headD false] ∧
      B (tup l) = [l.all fun w => (F w).headD false] := by sorry
