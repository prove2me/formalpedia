-- Prove2me | Theorems.hex_aa.hex_f4.Thm_APSCounting893_Main_division_to_polynomial_native_reduction
-- name    : APSCounting893.Main.division_to_polynomial_native_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:46:47.614503+00:00
-- url     : https://prove2.me/theorems/aaf486fe-a8d4-5e52-b63e-a468500ccf71
-- title:
--   Uniform native division removal preserving APS over the same coefficient field
-- statement:
--   There is one total ordinary polynomial-time word function that transforms every valid circuit with division gates into a valid division-free circuit over the same coefficient presentation, using one additional input variable, with
--   $$
--   f(0\Vert\operatorname{encode}(P)\Vert\operatorname{encode}(C))
--   =0\Vert\operatorname{encode}(P)\Vert\operatorname{encode}(D),
--   \qquad
--   \operatorname{APS}(D)\iff\operatorname{APS}(C).
--   $$
--   Validity uses the actual fraction-field circuit semantics: original divisors are nonzero rational functions and original outputs are polynomials. No divisor is required to be nonzero at every point. The same function works for all rational, number-field and finite-field presentations. It is total on malformed words; no correctness is required there.
--
--   This is Remark 1.5's common-denominator construction: write $f_i=P_i/Q$ using shared numerator/denominator circuits and emit $uP_i$ together with $uQ-1$. The transformation does not expand polynomials or assume polynomial expanded degree.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3, Remarks 1.5–1.6, printed p. 3, and proof of Theorem 1.3 / Remark 6.7, printed pp. 26–27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.division_to_polynomial_native_reduction :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (C : ArithmeticCircuit n),
        ValidCircuit P C →
        ∃ D : ArithmeticCircuit (n+1),
          ValidCircuit P D ∧
          (∀ g∈D.gates,match g with | .div _ _ => False | _ => True) ∧
          f ([false] ++ P.encode ++ C.encode)=[false] ++ P.encode ++ D.encode ∧
          (PolynomialAPS P (circuitPolynomials P D) ↔
            PolynomialAPS P (circuitPolynomials P C)) := by sorry
