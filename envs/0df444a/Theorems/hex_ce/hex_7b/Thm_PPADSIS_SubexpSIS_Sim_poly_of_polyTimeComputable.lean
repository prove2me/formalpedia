-- Prove2me | Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
-- name    : PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable
-- status  : Proved
-- author  : @arka
-- created : 2026-12-01T23:31:51.779505+00:00
-- url     : https://prove2.me/theorems/ce7bc499-04e7-5b21-8210-e873f685929b
-- title:
--   PolyTimeComputable functions are Automatic.Poly
-- statement:
--   Mathlib-style polynomial-time computability implies polynomial time in the `Automatic.Poly` library.
--
--   Let $f:\{0,1\}^*\to\{0,1\}^*$ be computable by a multi-stack Turing machine within polynomially many steps in the length of the input (`PolyTimeComputable`, built on Mathlib's `TM2ComputableInPolyTime`). Then $f$ is polynomial time in the sense of `Automatic.Poly`:
--   $$\mathsf{PolyTimeComputable}(f)\ \Longrightarrow\ \mathsf{Poly}(f).$$
--
--   This bridges the two models of polynomial time used on the platform: results stated with Mathlib's Turing machines (for example probabilistic polynomial-time algorithms with explicit coins) can be composed with the `Automatic.Poly` combinators and with uniform circuit compilers. The converse direction is the standard compilation of `Automatic.Poly` programs to Turing machines.
--
--   **Formalization Note** The proof runs a clocked simulation of the given machine for the polynomial number of steps it is guaranteed to use.
-- source:
--   Formalization infrastructure for Choudhuri, PPAD Hardness from SIS, STOC 2027 submission (manuscript sha256 17abad73…): used to make the algorithms of §4 (uuSNARGs, tree puzzles) polynomial-time functions in the proof of Corollary 4.8

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability

namespace PPADSIS.SubexpSIS.Sim
open OAI.MetricKMedian.Binary.Automatic

theorem poly_of_polyTimeComputable {f : List Bool → List Bool}
    (h : QAlgorithms.Complexity.PolyTimeComputable f) : Poly f := by sorry

end PPADSIS.SubexpSIS.Sim
