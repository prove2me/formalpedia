-- Prove2me | Theorems.hex_b2.hex_ac.Thm_QACTC0Aux_claim28_circuit
-- name    : QACTC0Aux.claim28_circuit
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:39:55.813392+00:00
-- url     : https://prove2.me/theorems/b2ac56a5-8355-5222-b666-9b4ca8b7f6d0
-- title:
--   Parallel W-test QAC circuit (Claim 28, circuit half)
-- statement:
--   The QAC-circuit half of Claim 28 of Grier--Morris--Wu
--   (arXiv:2601.03243v1, Appendix C.1, p. 24). There are constants $D,K$ such that
--   for all $n,m\ge 1$ some depth-$D$ QAC circuit with ancilla register $a\\le K((n+1)m)^K$,
--   on the input state $|x\rangle|W_x\rangle^{\otimes m}$ (padded with $|0\rangle$
--   ancillas), outputs $1$ with probability $1$ when $|x|=n/2$, and outputs $0$
--   with probability at least $1-(1-1/n^2)^m$ otherwise; the ancilla count satisfies
--   $a\le K((n+1)m)^K$. This is only the circuit construction; the numerical
--   two-sided estimate is a separate proved theorem.
-- source:
--   Grier, Morris, Wu, QAC^0 Contains TC^0 (with Many Copies of the Input), arXiv:2601.03243v1, Appendix C.1, Claim 28, p. 24, first conjunct (the parallel W-test circuit). Split off from the platform statement of QACTC0.claim_28; the numerical conjunct is published separately as QACTC0Aux.bernoulli_block_bound.

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_67.hex_ed.Def_QACTC0_WStates

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0Aux

/-- The QAC-circuit half of `QACTC0.claim_28` (arXiv:2601.03243v1, p. 24). -/
theorem claim28_circuit :
    ∃ D K : ℕ, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ∃ (a : ℕ) (C : QACCircuit ((Fin n ⊕ (Fin m × Fin n)) ⊕ Fin a) D)
        (out : (Fin n ⊕ (Fin m × Fin n)) ⊕ Fin a),
        a ≤ K * ((n + 1) * m) ^ K ∧ ∀ x : Fin n → Bool,
          (2 * hammingWeight x = n →
            probOut C.matrix out (padZeros (phiState n m x)) true = 1) ∧
          (2 * hammingWeight x ≠ n →
            1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ≤
              probOut C.matrix out (padZeros (phiState n m x)) false) := by sorry

end QACTC0Aux
