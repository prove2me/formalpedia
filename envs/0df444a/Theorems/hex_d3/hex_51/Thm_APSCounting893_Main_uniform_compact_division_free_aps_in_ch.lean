-- Prove2me | Theorems.hex_d3.hex_51.Thm_APSCounting893_Main_uniform_compact_division_free_aps_in_ch
-- name    : APSCounting893.Main.uniform_compact_division_free_aps_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:10:21.731949+00:00
-- url     : https://prove2.me/theorems/d3511e70-80d8-5bed-ba31-ce7a5b49e7a8
-- title:
--   Uniform APS upper bound for compact division-free circuits
-- statement:
--   There is one total language at one fixed level of the Counting Hierarchy that agrees with APS on every valid tagged division-free circuit over every supported rational, number-field or finite-field presentation, provided its nominal input arity is at most one plus its gate count:
--   $$
--   n\le |\operatorname{gates}(C)|+1
--   \quad\Longrightarrow\quad
--   L(0\Vert\operatorname{encode}(P)\Vert\operatorname{encode}(C))
--   \iff 0\in\overline{F(\overline{k}^{\,n})}^{\mathrm{Zar}}.
--   $$
--   The level, language and machine are independent of the field presentation and circuit. Answers on invalid encodings or failed promises are unrestricted. Native active-variable compression reduces arbitrary division-free circuits to this input-size normalization without changing their polynomial image.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3 and its proof, printed pp. 3 and 26–27; preliminary variable-label normalization for the ordinary binary circuit model and the input reduction of Proposition 3.14. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.uniform_compact_division_free_aps_in_ch :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (C : ArithmeticCircuit n),
        n≤C.gates.length+1 → ValidCircuit P C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        (L ([false]++P.encode++C.encode) ↔ PolynomialAPS P (circuitPolynomials P C)) := by sorry
