-- Prove2me | Theorems.hex_4f.hex_60.Thm_APSCounting893_Main_weighted_parameter_circuit_correctness_over
-- name    : APSCounting893.Main.weighted_parameter_circuit_correctness_over
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:05:53.183802+00:00
-- url     : https://prove2.me/theorems/4f60b687-47b5-5c1a-8e13-6256c7e81a18
-- title:
--   Weighted parameter circuits over arbitrary presented coefficient fields
-- statement:
--   Let P be any supported coefficient presentation, let C be a valid division-free r-input circuit over its actual field E, and let $f\in E[T]$. Suppose a list of input scalar encodings represents, as singleton power-basis scalars, exactly the coefficients of f from degree zero through its degree; assume each singleton scalar is valid for P. Select an input coordinate j and a natural number D.
--
--   The explicit shared circuit W constructed by appending input-coordinate outputs, building the weighted sparse-output circuit, and composing them is valid and division-free over P. It has m plus one plus r outputs, where m is the original output count, and represents exactly
--   $$
--   W(Y)=\left(C(Y),f(Y_j),(f(Y_j)Y_i^{dD})_{i=1}^r\right),
--   \qquad d=\deg f.
--   $$
--   The equality is between actual represented polynomial families, with explicit output-index correspondence.
--
--   This holds for every supported number field and finite field, without a characteristic bound or expanded-degree promise. The scalar and coefficient-list conditions specify the intermediate construction interface, allowing canonical finite-field coordinates as well as rational coordinates.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, input-size and circuit discussion, printed p. 15; Remark 6.7, printed p. 27, coefficient-field extensions; Theorem 3.11, printed p. 13, and Proposition 4.5, printed p. 18, residue specialization. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the derived shared-circuit implementation of the explicitly proved weighted parameter reduction. It generalizes weighted_parameter_circuit_correctness from rational coefficients to arbitrary supported coefficient presentations, retaining the exact scalar coefficient-encoding hypotheses.

import Definitions.hex_10.hex_46.Def_APSCounting893_Main_WeightedParameterCircuitBuilder
import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.weighted_parameter_circuit_correctness_over (P : CoefficientPresentation) {r : ℕ} (C : ArithmeticCircuit r)
    (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (f : Polynomial P.Field) (cs : List ℚ)
    (hLength : cs.length=f.natDegree+1)
    (hCoord : ∀ k : Fin cs.length,P.scalar [cs[k]]=f.coeff k.val)
    (hScalars : ∀ q∈cs,P.ValidScalar [q]) (j : Fin r) (D : ℕ) :
    let W := weightedParameterCircuit C cs j (f.natDegree*D)
    ValidCircuit P W ∧
      (∀ g∈W.gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : W.outputs.length=C.outputs.length+(1+r),
        ∀ k : Fin (C.outputs.length+(1+r)),
          circuitPolynomials P W (Fin.cast hCount.symm k)=
            weightedParameterSystem (K:=P.Field) (fun i => circuitPolynomials P C i) f j D k := by sorry
