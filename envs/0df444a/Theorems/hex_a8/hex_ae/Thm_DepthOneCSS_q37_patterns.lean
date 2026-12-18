-- Prove2me | Theorems.hex_a8.hex_ae.Thm_DepthOneCSS_q37_patterns
-- name    : DepthOneCSS.q37_patterns
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:06.427145+00:00
-- url     : https://prove2.me/theorems/a8ae5310-261a-57a3-9ed3-6c8671d52327
-- title:
--   Three-fault patterns — undetectable logicals on three parts lie on a line of $PG(3,2)$ or the three triples through a Fano point
-- statement:
--   For $Q_{37}$: every nontrivial logical operator meeting at most three sets $F_i$ meets exactly the three sets of a line of $PG(3,2)$ (three seed points summing to zero), and every nontrivial logical operator meeting at most three parts of the line partition meets exactly the three line triples through one of the seven Fano points.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: a partition B of the qubits → a part-label function B : qubits → β (parts = fibres); reason: every partition is the fibre partition of its label map
--   - encoding: Q37, the code obtained from lift:ghz37 by the 304-CNOT final circuit (not listed) → q37: the positive CSS code whose stabilizer spaces are spanned by the 18 + 18 checks of Table IV, transcribed from the page image (p. 22); reason: the paper states that the final circuit reproduces exactly the stabilizer spaces of Table IV; the circuit itself is not printed
--   - reading: 'three faulty native gates can apply an undetectable logical operator only in two kinds of patterns' → every nontrivial logical whose support meets at most three parts meets exactly the parts of one pattern; reason: an undetectable logical error on the faulty parts is a nontrivial logical supported on them
-- source:
--   arXiv:2610.06730v1, Three-fault patterns (Appendix B 3, PDF 20), p. 20

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Three-fault patterns (Appendix B 3, p. 20). Three faulty native gates can apply an undetectable
logical operator only on the three sets `F_i` of one of the 35 lines of `PG(3,2)` (parity layer)
or on the three line triples through one of the seven Fano points (line layer): every nontrivial
logical operator meeting at most three parts meets exactly such a pattern. -/
theorem q37_patterns :
    (∀ a b : BVec (Fin 37), q37.IsNontrivialLogical a b →
      CSSCode.partsMet f37Part (pauliSupp a b) ≤ 3 →
        ∃ T : Finset (Fin 15), IsRMLine T ∧ (pauliSupp a b).image f37Part = T) ∧
    (∀ a b : BVec (Fin 37), q37.IsNontrivialLogical a b →
      CSSCode.partsMet linePart (pauliSupp a b) ≤ 3 →
        ∃ p ∈ fanoPlane, (pauliSupp a b).image linePart =
          (univ.filter fun j => p ∈ lineSeed j).image Sum.inl) := by sorry

end DepthOneCSS
