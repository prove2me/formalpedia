-- Prove2me | Theorems.hex_5a.hex_03.Thm_APSCounting893_Main_compose_circuit_correctness
-- name    : APSCounting893.Main.compose_circuit_correctness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:24:20.183248+00:00
-- url     : https://prove2.me/theorems/5a032e88-061e-5630-a99d-1c4ec008bcac
-- title:
--   Exact polynomial semantics of shared-DAG circuit composition
-- statement:
--   Let $P$ be a supported coefficient presentation. Let $C$ be a valid division-free arithmetic circuit on $n$ input variables, and let $B$ be a valid division-free circuit on $r$ input variables with exactly $n$ ordered outputs. The published composed circuit is valid, division-free, has the same number and order of outputs as $C$, and represents exactly
--   $$
--   (C\circ B)_j(X)=C_j(B_1(X),\ldots,B_n(X)).
--   $$
--   The identity holds in the polynomial ring over the actual coefficient field of $P$, before evaluation or passage to any algebraic closure. The constructor retains shared gates: its gate count is the sum of the two original gate counts plus one zero gate. This result supports succinct affine input restriction and linear output projection in the APS input reduction.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3 and its proof, printed pp. 3 and 26–27; preliminary variable-label normalization for the ordinary binary circuit model and the input reduction of Proposition 3.14. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_db.hex_88.Def_APSCounting893_Main_CircuitSubstitutionBuilder
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.compose_circuit_correctness {n r : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (B : ArithmeticCircuit r)
    (hC : ValidCircuit P C) (hB : ValidCircuit P B)
    (hCNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (hBNoDiv : ∀ g∈B.gates,match g with | .div _ _ => False | _ => True)
    (hCount : B.outputs.length=n) :
    ValidCircuit P (composeCircuit C B) ∧
      (∀ g∈(composeCircuit C B).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hOutCount : (composeCircuit C B).outputs.length=C.outputs.length,
        ∀ j : Fin C.outputs.length,
          circuitPolynomials P (composeCircuit C B) (Fin.cast hOutCount.symm j)=
            MvPolynomial.eval₂Hom MvPolynomial.C
              (fun i : Fin n => circuitPolynomials P B (Fin.cast hCount.symm i))
              (circuitPolynomials P C j) := by sorry
