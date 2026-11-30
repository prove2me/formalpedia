-- Prove2me | Theorems.hex_db.hex_1d.Thm_APSCounting893_Main_active_variable_native_reduction
-- name    : APSCounting893.Main.active_variable_native_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:09:17.47703+00:00
-- url     : https://prove2.me/theorems/db1d0169-4c54-5acf-a33b-d8c732e00f0d
-- title:
--   Native compression of active circuit variables over all supported fields
-- statement:
--   One total ordinary polynomial-time word function compresses the input coordinates of every valid division-free circuit, uniformly over every supported coefficient presentation $P$. For a circuit $C$, it emits a valid division-free circuit $D$ such that
--   $$
--   k\le |\operatorname{gates}(C)|+1,\qquad
--   f(0\Vert\operatorname{encode}(P)\Vert\operatorname{encode}(C))
--   =0\Vert\operatorname{encode}(P)\Vert\operatorname{encode}(D),
--   $$
--   and
--   $$
--   \operatorname{APS}(D)\iff\operatorname{APS}(C).
--   $$
--   Here $k$ is the input arity of $D$. Constants, field data, wires and outputs are preserved. The construction lists the occurring variable labels and renames each to its first position, reserving a default coordinate. Repeated labels and empty variable lists are allowed. This normalization ensures that a binary nominal arity does not force polynomial-time preprocessing to enumerate unused coordinates.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3 and its proof, printed pp. 3 and 26–27; preliminary variable-label normalization for the ordinary binary circuit model and the input reduction of Proposition 3.14. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.active_variable_native_reduction :
    ∃ f : Word → Word, Turing.MultiTapeTM.ComputableTidilyInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (C : ArithmeticCircuit n),
        ValidCircuit P C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        ∃ (k : ℕ) (D : ArithmeticCircuit k), k≤C.gates.length+1 ∧ D.gates.length=C.gates.length ∧
          ValidCircuit P D ∧
          (∀ g∈D.gates,match g with | .div _ _ => False | _ => True) ∧
          f ([false]++P.encode++C.encode)=[false]++P.encode++D.encode ∧
          (PolynomialAPS P (circuitPolynomials P D) ↔
            PolynomialAPS P (circuitPolynomials P C)) := by sorry
