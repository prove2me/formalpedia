-- Prove2me | Theorems.hex_71.hex_40.Thm_APSCounting893_Main_common_denominator_circuit_correctness
-- name    : APSCounting893.Main.common_denominator_circuit_correctness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:47:49.348436+00:00
-- url     : https://prove2.me/theorems/71402958-1e9a-519e-9d0d-d02bb3e31a7f
-- title:
--   The shared common-denominator circuit represents a nonzero denominator and all cleared numerators
-- statement:
--   Let $C$ be any valid arithmetic circuit over a supported coefficient presentation $P$, with output polynomials $f_1,\ldots,f_m$. The explicit common-denominator constructor produces a valid division-free circuit $B$ with exactly $m+1$ outputs. There is a nonzero polynomial $Q$ over the same constructed coefficient field such that these ordered output polynomials are
--   $$
--   (Q,\ Qf_1,\ldots,Qf_m).
--   $$
--   All identities hold in the polynomial ring before pointwise evaluation. The original circuit may contain divisions by rational functions that vanish at some points, and its expanded polynomial degrees need not be polynomially bounded. The statement holds uniformly over rational, number-field and finite-field presentations.
--
--   This supplies the common polynomial denominator required by Remark 1.5 while retaining the shared arithmetic DAG. Adding a new variable $u$ and forming $uQ-1,uQf_1,\ldots,uQf_m$ is the remaining polynomial circuit construction in the division-removal reduction.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 1.5 (Division Gates), printed p. 3; field extension in Remarks 1.6 and 6.7, pp. 3 and 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_de.hex_d1.Def_APSCounting893_Main_CommonDenominatorCircuitBuilder
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.common_denominator_circuit_correctness {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C) :
    let B := commonDenominatorCircuit C
    ValidCircuit P B ∧
      (∀ g∈B.gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : B.outputs.length=C.outputs.length+1,
        ∃ Q : MvPolynomial (Fin n) P.Field, Q≠0 ∧
          ∀ j : Fin (C.outputs.length+1),
            circuitPolynomials P B (Fin.cast hCount.symm j)=
              Fin.cases Q (fun i => Q*circuitPolynomials P C i) j := by sorry
