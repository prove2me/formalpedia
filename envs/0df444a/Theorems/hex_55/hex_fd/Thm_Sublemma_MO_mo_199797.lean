-- Prove2me | Theorems.hex_55.hex_fd.Thm_Sublemma_MO_mo_199797
-- name    : Sublemma.MO.mo_199797
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-17T01:35:55.356486+00:00
-- url     : https://prove2.me/theorems/55fd07be-c9bd-5fdd-a327-e36a8a87536e
-- title:
--   Estimating the growth rate of nondeterministic finite automata
-- statement:
--   # Estimating the growth rate of nondeterministic finite automata
--
--   Source: https://mathoverflow.net/questions/199797
--
--   The source asks for efficient computation or approximation of the exponential
--   language growth rate. It does not prescribe an error model or specify whether
--   randomization is allowed. This proposed formalization asks for a fully
--   polynomial-time randomized relative-error approximation scheme (FPRAS).
--   It addresses the approximation alternative, not deterministic approximation
--   or exact computation. The parameters are 1/k for the relative error and 2^(-s)
--   for the failure probability; their unary encodings implement the usual
--   polynomial dependence on k and s.
--
--   The growth rate is defined by the limsup of the positive-length accepted-word
--   counts raised to the reciprocal length. In spectral-radius terminology the
--   DFA must retain only states on accepting runs, and matrix entries count letters.
--   A limsup accommodates periodic languages and the growth rate is zero for
--   finite languages. The result is stated for epsilon-free NFAs; epsilon moves
--   can be removed in polynomial time before applying it.
-- source:
--   https://mathoverflow.net/questions/199797

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.NFA
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Order.LiminfLimsup
import Mathlib
import Definitions.hex_bb.hex_2a.Def_Sublemma_Rem_mo_199797

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_199797 :
    ∃ (run : List Bool → List Bool) (randomBits : Polynomial ℕ),
      bitPolynomialTime run ∧
      ∀ (A : InputNFA) (k s : ℕ), 0 < A.alphabetSize → 2 ≤ k → 1 ≤ s →
        let r := randomBits.eval (encodeInstance A k s).length
        (2 ^ s - 1) * 2 ^ r ≤ 2 ^ s * successfulTapes run A k s r := by sorry
end Sublemma.MO
