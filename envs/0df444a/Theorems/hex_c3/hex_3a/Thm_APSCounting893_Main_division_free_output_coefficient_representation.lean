-- Prove2me | Theorems.hex_c3.hex_3a.Thm_APSCounting893_Main_division_free_output_coefficient_representation
-- name    : APSCounting893.Main.division_free_output_coefficient_representation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:11:07.061942+00:00
-- url     : https://prove2.me/theorems/c33aaa76-beb5-5cd6-9987-e261df90dd1a
-- title:
--   One positive denominator represents every coefficient of a division-free circuit output
-- statement:
--   Let $C$ be a valid rational arithmetic circuit with no division gates, and fix an output $f$. Write $L$ for its binary encoding length and $s$ for its number of gates. There exist an actual integer polynomial $P$ and a positive integer $d$ such that, for every monomial exponent $e$,
--   $$[X^e]f=\frac{[X^e]P}{d}.$$
--   The same denominator works for all coefficients, and
--   $$\operatorname{bitlength}(|[X^e]P|),\ \operatorname{bitlength}(d)\le(L+1)2^s+1.$$
--   This is the precise gatewise denominator-clearing step before coefficient packing in Section 3.4. It retains the represented polynomial semantics of the input DAG and gives a uniform coefficient representation without a polynomial-degree promise or expansion of the output.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, PDF/printed p. 15, gatewise clearing of rational denominators before the Kronecker coefficient-bit reduction; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.division_free_output_coefficient_representation {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hDivFree : ∀ g ∈ C.gates,match g with | .div _ _=>False | _=>True)
    (j : Fin C.outputs.length) :
    ∃ (P : MvPolynomial (Fin n) ℤ) (d : ℕ),0<d ∧
      (∀ e,(circuitPolynomials .rational C j).coeff e=
        ((P.coeff e : ℤ) : CoefficientPresentation.rational.Field)/(d : CoefficientPresentation.rational.Field)) ∧
      (∀ e,(P.coeff e).natAbs.bits.length ≤ (C.encode.length+1)*2^C.gates.length+1) ∧
      d.bits.length ≤ (C.encode.length+1)*2^C.gates.length+1 := by sorry
