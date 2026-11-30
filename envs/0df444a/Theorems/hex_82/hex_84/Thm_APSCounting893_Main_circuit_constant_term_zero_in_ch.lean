-- Prove2me | Theorems.hex_82.hex_84.Thm_APSCounting893_Main_circuit_constant_term_zero_in_ch
-- name    : APSCounting893.Main.circuit_constant_term_zero_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:47:33.860146+00:00
-- url     : https://prove2.me/theorems/82840647-ae19-5e60-8943-89d90eea4d45
-- title:
--   Uniform CH constant-term vanishing for succinct rational circuits
-- statement:
--   There is one total language in the Counting Hierarchy that tests whether a selected output polynomial of a valid division-free rational arithmetic circuit has zero constant term:
--   $$
--   L(\langle\operatorname{encode}(C),\operatorname{bits}(o)\rangle)
--   \iff [X^0]\,f_o=0.
--   $$
--   Here $o$ is an index in the ordered output list, $f_o$ is its actual represented polynomial, and the circuit arity satisfies $n\le |\operatorname{encode}(C)|$. The level, language and machine are independent of the circuit, arity and selected output. Answers outside these promises are unrestricted.
--
--   This tests a single coefficient without expanding the output polynomial or writing its possibly exponentially long numerator. It supplies the origin-evaluation test in the zero-dimensional case of the APS algorithm.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 6.4, Lemma 6.5 coefficient-vanishing test, and proof of Theorem 1.3, printed pp. 25–27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.circuit_constant_term_zero_in_ch :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (o : Fin C.outputs.length),
        n≤C.encode.length → ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        (L (pairWord C.encode o.val.bits) ↔ (circuitPolynomials .rational C o).coeff 0=0) := by sorry
