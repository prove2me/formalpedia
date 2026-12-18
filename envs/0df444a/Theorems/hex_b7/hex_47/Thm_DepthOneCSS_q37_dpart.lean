-- Prove2me | Theorems.hex_b7.hex_47.Thm_DepthOneCSS_q37_dpart
-- name    : DepthOneCSS.q37_dpart
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:16:46.664075+00:00
-- url     : https://prove2.me/theorems/b747def3-24cc-5f5f-a589-5022ab0688c0
-- title:
--   Partition distances of the $Q_{37}$ layers — $3$, $3$ and $7$
-- statement:
--   For $Q_{37}$: the partition into the sets $F_i$ (parity layer) and the partition into the seven line triples and 16 singletons (line layer) both have $d_{\mathrm{part}}=3$ — $\bar Z$ lies on three sets $F_i$ and $X_{1,\dots,7,16,17}$ on the first three triples — and the partition of two blocks into pairs of corresponding qubits (bitwise CNOT) has $d_{\mathrm{part}}=7$.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: a partition B of the qubits → a part-label function B : qubits → β (parts = fibres); reason: every partition is the fibre partition of its label map
--   - encoding: Q37, the code obtained from lift:ghz37 by the 304-CNOT final circuit (not listed) → q37: the positive CSS code whose stabilizer spaces are spanned by the 18 + 18 checks of Table IV, transcribed from the page image (p. 22); reason: the paper states that the final circuit reproduces exactly the stabilizer spaces of Table IV; the circuit itself is not printed
-- source:
--   arXiv:2610.06730v1, Partition distances of the Q37 layers (Appendix B 3, PDF 20), p. 20

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Partition distances of the `Q37` layers (Appendix B 3, p. 20). Both single-block layers have
exactly `d_part = 3`: the parity layer on the partition into the sets `F_i` (`Z̄` of Eq. (B3) lies
on three sets `F_i`) and the line layer on the seven line triples and 16 idle singletons
(`X_{1,…,7,16,17}` lies on the first three triples); bitwise CNOT between two blocks (parts: pairs
of corresponding qubits) has `d_part = 7`. -/
theorem q37_dpart :
    q37.partDist f37Part = 3 ∧ q37.partDist linePart = 3 ∧
    (q37.prod q37).partDist blockPairPart = 7 ∧
    q37.IsNontrivialLogical 0 q37Zbar ∧ CSSCode.partsMet f37Part (pauliSupp 0 q37Zbar) = 3 ∧
    q37.IsNontrivialLogical (lab [1, 2, 3, 4, 5, 6, 7, 16, 17]) 0 ∧
    CSSCode.partsMet linePart (pauliSupp (lab [1, 2, 3, 4, 5, 6, 7, 16, 17]) 0) = 3 := by sorry

end DepthOneCSS
