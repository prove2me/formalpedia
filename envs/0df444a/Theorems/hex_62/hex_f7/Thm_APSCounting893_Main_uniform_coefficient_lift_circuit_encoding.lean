-- Prove2me | Theorems.hex_62.hex_f7.Thm_APSCounting893_Main_uniform_coefficient_lift_circuit_encoding
-- name    : APSCounting893.Main.uniform_coefficient_lift_circuit_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:40:32.640099+00:00
-- url     : https://prove2.me/theorems/62f74f4f-ec2d-5087-b574-3adcdf8b4636
-- title:
--   Uniform polynomial-time construction of a coefficient-lift circuit
-- statement:
--   There is one total polynomial-time binary-word function h such that, for every arithmetic circuit C of arity n satisfying
--   $$
--   n\le |C.\mathrm{gates}|+1,
--   $$
--   the function transforms the circuit encoding into the encoding of its rational coefficient-lift circuit:
--   $$
--   h(\operatorname{enc}(C))=\operatorname{enc}(C_{\mathrm{lift}}).
--   $$
--   The function is realized by an actual uniform finite multitape machine. The input circuit can have any gate list, including division gates or failed semantic promises. Its behavior on malformed inputs and on circuits failing the stated arity bound is unrestricted.
--
--   The arity bound ensures that writing the sparse substitution coordinates takes polynomial space and time. The converter clamps a decoded binary arity before any unary iteration. Coefficient-list lengths and binary exponents remain part of the actual input and output encodings.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, number-field representations and coefficient-field extension, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Compare AGS26 Lemma 6.8, printed p. 50, coefficient lifting to an algebraic parameter. This contribution implements the coefficient-lifting step with a shared arithmetic circuit; the weighted APS specialization step is separate.

import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
set_option autoImplicit false
open APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem APSCounting893.Main.uniform_coefficient_lift_circuit_encoding :
    ∃ f : Word → Word,ComputableTidilyInPolyTime f encBits encBits ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),n≤C.gates.length+1 →
        f C.encode=(coefficientLiftCircuit C).encode := by sorry
