-- Prove2me | Theorems.hex_5e.hex_af.Thm_APSCounting893_Main_uniform_division_free_circuit_coefficient_access
-- name    : APSCounting893.Main.uniform_division_free_circuit_coefficient_access
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:05:51.731103+00:00
-- url     : https://prove2.me/theorems/5eaf7052-f756-5cf7-bd6c-6067f1597c7f
-- title:
--   Uniform CH access to actual division-free circuit coefficients
-- statement:
--   There is one family of unreduced rational representations $\rho(w)=(a_w,b_w)$, with positive denominators, whose sign, numerator and denominator bit language belongs to one fixed counting level, 18763 in this implementation. There are constants $C,E$, chosen before every input, such that
--   $$\operatorname{bits}(|a_w|),\operatorname{bits}(b_w)\le 2^{C(|\operatorname{unframe}(w)|+1)^E}.$$
--   For every valid division-free rational arithmetic circuit $A$ with $n$ variables, an output wire $o$, and an exponent vector $e\in\mathbb N^n$, write $x$ for the circuit encoding followed by the binary output-wire index. If $n\le |x|$, then
--   $$\rho\bigl(\operatorname{frame}(x)\,\Vert\,\operatorname{encodeList}(e)\bigr).\mathrm{value}=[X^e]f_o.$$
--   Here $f_o$ is the actual polynomial represented by that output, including its rational scalar constants. The resource bound depends on the circuit/output word alone, independently of the exponent vector and every later bit address. The family is total on malformed words, with no coefficient correctness promise on them. This implements gatewise denominator clearing and Kronecker coefficient access for succinct circuit inputs.
-- source:
--   Derived implementation of Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, PDF/printed p. 15; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The source clears rational denominators gate by gate and applies Kronecker substitution without expanding circuit outputs. The fixed level is an implementation bound, not a numerical bound asserted by the source.

import Definitions.hex_eb.hex_96.Def_APSCounting893_Main_CoefficientSourceData
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_division_free_circuit_coefficient_access :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 18763 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E (unframe x).length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E (unframe x).length) ∧
      ∀ (n : ℕ) (A : ArithmeticCircuit n) (o : Fin A.outputs.length) (e : Fin n →₀ ℕ),
        ValidCircuit .rational A →
        (∀ g ∈ A.gates,match g with | .div _ _=>False | _=>True) →
        n ≤ (A.encode++(A.outputs[o]).bits).length →
        (rho (frame (A.encode++(A.outputs[o]).bits)++encodeList encodeNat (List.ofFn (fun i=>e i)))).value=
          (circuitPolynomials .rational A o).coeff e := by sorry
