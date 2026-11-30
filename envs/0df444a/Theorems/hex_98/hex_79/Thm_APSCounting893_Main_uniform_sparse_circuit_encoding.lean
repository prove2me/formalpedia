-- Prove2me | Theorems.hex_98.hex_79.Thm_APSCounting893_Main_uniform_sparse_circuit_encoding
-- name    : APSCounting893.Main.uniform_sparse_circuit_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:45:34.083131+00:00
-- url     : https://prove2.me/theorems/9879985d-0ee0-5854-acb7-4d5516a26db3
-- title:
--   Uniform native encoding of the explicit sparse circuit construction
-- statement:
--   There is one total polynomial-time function $f$ on binary words that emits the exact tagged encoding of the explicit shared-DAG sparse circuit constructor:
--   $$
--   f(1\,\Vert\,\operatorname{encode}(P)\,\Vert\,\operatorname{encode}(S))
--   =
--   0\,\Vert\,\operatorname{encode}(P)\,\Vert\,\operatorname{encode}(C_S).
--   $$
--   Here $P$ is any supported rational, number-field or finite-field presentation, $S$ is any typed sparse system with binary exponents, and $C_S$ is the published sparse circuit construction. The same input arity and complete coefficient-presentation encoding are preserved. The function does not test irreducibility or invoke an arithmetic, field-validity or APS oracle. It is total on malformed binary words, with unrestricted output there.
--
--   The algorithm and polynomial bound are uniform in all presentations, arities and systems. Scalar semantic validity is unnecessary for this encoding identity; it is used separately to prove validity and APS correctness of the generated circuit.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remarks 1.4–1.6 and proof of Theorem 1.3 (polynomial-time sparse conversion by repeated squaring), printed pp. 3 and 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_68.hex_44.Def_APSCounting893_Main_SparseCircuitBuilder
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.uniform_sparse_circuit_encoding :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (S : SparseSystem n),
        f ([true] ++ P.encode ++ encodeSparse S)=
          [false] ++ P.encode ++ (sparseToArithmeticCircuit S).encode := by sorry
