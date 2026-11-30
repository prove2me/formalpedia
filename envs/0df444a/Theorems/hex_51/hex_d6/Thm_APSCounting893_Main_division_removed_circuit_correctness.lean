-- Prove2me | Theorems.hex_51.hex_d6.Thm_APSCounting893_Main_division_removed_circuit_correctness
-- name    : APSCounting893.Main.division_removed_circuit_correctness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:05:57.95285+00:00
-- url     : https://prove2.me/theorems/51d60993-1995-57a5-a89d-fb940b05d8c9
-- title:
--   The explicit division-free circuit preserves APS over every supported coefficient field
-- statement:
--   Let $C$ be any valid arithmetic circuit in $n$ variables over a supported coefficient presentation $P$, with output polynomials $f_1,\ldots,f_m$. Its explicit division-removal constructor produces a valid division-free circuit $D$ in $n+1$ variables over the same presentation. Its ordered output polynomials have the form
--   $$
--   (uQ(x)-1,\ uQ(x)f_1(x),\ldots,uQ(x)f_m(x))
--   $$
--   for a nonzero polynomial $Q$ over the actual constructed coefficient field. In particular,
--   $$
--   \operatorname{APS}(D)\iff\operatorname{APS}(C).
--   $$
--   APS uses image closure over that field's actual algebraic closure. The original division promises are checked in the rational-function field before pointwise evaluation; divisors may vanish at points. The result includes rational, number-field and finite-field presentations, without characteristic or separability restrictions.
--
--   This is the complete semantic correctness of Remark 1.5's shared-circuit division removal. The separate native word-conversion theorem supplies its uniform ordinary polynomial-time implementation.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 1.5 (Division Gates), printed p. 3; coefficient-field extensions in Remarks 1.6 and 6.7, pp. 3 and 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_84.hex_99.Def_APSCounting893_Main_DivisionRemovalCircuitBuilder
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.division_removed_circuit_correctness {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C) :
    let D := divisionRemovedCircuit C
    ValidCircuit P D ∧
      (∀ g∈D.gates,match g with | .div _ _ => False | _ => True) ∧
      (PolynomialAPS P (circuitPolynomials P D) ↔ PolynomialAPS P (circuitPolynomials P C)) ∧
      ∃ hCount : D.outputs.length=C.outputs.length+1,
        ∃ Q : MvPolynomial (Fin n) P.Field, Q≠0 ∧
          ∀ j : Fin (C.outputs.length+1),
            circuitPolynomials P D (Fin.cast hCount.symm j)=
              Fin.cases
                (MvPolynomial.X 0*MvPolynomial.rename Fin.succ Q-1)
                (fun i => MvPolynomial.X 0*MvPolynomial.rename Fin.succ
                  (Q*circuitPolynomials P C i)) j := by sorry
