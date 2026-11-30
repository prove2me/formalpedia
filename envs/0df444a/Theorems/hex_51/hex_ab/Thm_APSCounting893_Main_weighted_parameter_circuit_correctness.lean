-- Prove2me | Theorems.hex_51.hex_ab.Thm_APSCounting893_Main_weighted_parameter_circuit_correctness
-- name    : APSCounting893.Main.weighted_parameter_circuit_correctness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:58:37.742246+00:00
-- url     : https://prove2.me/theorems/51ab2109-e1ab-51cf-949c-15b43cf2fd2f
-- title:
--   A verified circuit for all weighted algebraic-parameter constraints
-- statement:
--   Let C be a valid division-free rational arithmetic circuit in r input variables, representing an m-output map F. Let f be any rational univariate polynomial, select an input coordinate j, and let D be a natural number. Put d equal to the natural degree of f.
--
--   The compiled weighted parameter circuit is valid and division-free and has m+1+r outputs. Under the explicit output-count identification, its polynomial map is
--   $$
--   x\longmapsto
--   \left(F(x),\ f(x_j),\ \bigl(f(x_j)x_i^{dD}\bigr)_{i=1}^r\right).
--   $$
--   The assertion includes every weighted coordinate and handles coinciding parameter and weighted coordinates by adding exponents. No nonzero, monic or irreducibility assumption on f is needed for this circuit identity, and no degree bound on F is required.
--
--   This theorem supplies the actual circuit realization used after the weighted APS equivalence. The computational time bound is a separate encoding theorem.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, coefficient-field extension; Theorem 3.11, printed p. 13, valuative characterization; Remarks 1.4–1.6, printed p. 3, succinct circuit and binary exponent representations. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the circuit realization of the separately proved derived weighted coefficient-lifting reduction, not a claim that the source literally states this constructor.

import Definitions.hex_10.hex_46.Def_APSCounting893_Main_WeightedParameterCircuitBuilder
import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.weighted_parameter_circuit_correctness {r : ℕ} (C : ArithmeticCircuit r)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (f : Polynomial ℚ) (j : Fin r) (D : ℕ) :
    let W := weightedParameterCircuit C (polynomialCoordinateList f) j (f.natDegree*D)
    ValidCircuit .rational W ∧
      (∀ g∈W.gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : W.outputs.length=C.outputs.length+(1+r),
        ∀ k : Fin (C.outputs.length+(1+r)),
          circuitPolynomials .rational W (Fin.cast hCount.symm k)=
            weightedParameterSystem (K:=ℚ) (fun i => circuitPolynomials .rational C i) f j D k := by sorry
