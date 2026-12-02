-- Prove2me | Theorems.hex_61.hex_42.Thm_APSCounting893_Main_uniform_circuit_aps_in_ch
-- name    : APSCounting893.Main.uniform_circuit_aps_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:17:58.431182+00:00
-- url     : https://prove2.me/theorems/61427c77-4bc3-5541-a1bc-919238bf8855
-- title:
--   One counting-hierarchy language for APS on all supported circuit coefficient fields
-- statement:
--   One total language $L$ at one fixed level of the counting hierarchy decides APS on every valid arithmetic circuit over every supported coefficient field:
--   $$
--   L(0\,\Vert\,\operatorname{encode}(P)\,\Vert\,\operatorname{encode}(C))
--   \iff
--   0\in\overline{F_C(\overline{K_P}^{\,n})}^{\,\mathrm{Zar}}.
--   $$
--   The presentation $P$ describes the rationals, a number field, or a finite field, using exactly the prescribed power-basis encodings. The circuit may have division gates; denominators are promised nonzero as rational functions and its outputs are promised polynomials. Input length includes all field and coefficient data. The deciding language and hierarchy level precede all presentations and circuits. Invalid encodings and failed semantic promises place no condition on $L$.
--
--   This is the circuit-input part of Theorem 1.3 together with the stated coefficient-field extensions. Sparse input is handled separately by a uniform polynomial-time conversion.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3, Remarks 1.4–1.6, proof of Theorem 1.3 and Remark 6.7, printed pp. 3 and 26–27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.uniform_circuit_aps_in_ch :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (C : ArithmeticCircuit n),
        ValidCircuit P C →
        (L ([false] ++ P.encode ++ C.encode) ↔ PolynomialAPS P (circuitPolynomials P C)) := by sorry
