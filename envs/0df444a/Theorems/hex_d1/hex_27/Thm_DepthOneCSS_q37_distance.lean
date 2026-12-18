-- Prove2me | Theorems.hex_d1.hex_27.Thm_DepthOneCSS_q37_distance
-- name    : DepthOneCSS.q37_distance
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:00.621031+00:00
-- url     : https://prove2.me/theorems/d127455d-8ba5-5bb4-bb9d-7d2e5796d12b
-- title:
--   Distance of $Q_{37}$ — a $[[37,1,7]]$ code with weight-seven logicals $\bar X$, $\bar Z$
-- statement:
--   $Q_{37}$ (Table IV) is a valid CSS code with one logical qubit and $d_X=d_Z=7$: no logical operator, X, Z or mixed, has weight at most six, and $\bar X=X_{2,3,5,6,7,17,22}$, $\bar Z=Z_{1,8,9,16,17,30,31}$ (Eq. (B3)) are anticommuting nontrivial logicals of weight seven.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: Q37, the code obtained from lift:ghz37 by the 304-CNOT final circuit (not listed) → q37: the positive CSS code whose stabilizer spaces are spanned by the 18 + 18 checks of Table IV, transcribed from the page image (p. 22); reason: the paper states that the final circuit reproduces exactly the stabilizer spaces of Table IV; the circuit itself is not printed
-- source:
--   arXiv:2610.06730v1, Distance of Q37 (Appendix B 2, PDF 20), p. 20

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Distance of `Q37` (Appendix B 2, p. 20). The code `Q37` of Table IV (18 + 18 commuting checks)
encodes one logical qubit and has `d_X = d_Z = 7`: no logical operator has weight at most six,
and the two operators `X̄ = X_{2,3,5,6,7,17,22}`, `Z̄ = Z_{1,8,9,16,17,30,31}` of Eq. (B3) have weight
seven. `Q37` is a `[[37,1,7]]` code. -/
theorem q37_distance :
    q37.IsValid ∧ q37.numLogical = 1 ∧ q37.dX = 7 ∧ q37.dZ = 7 ∧ q37.dist = 7 ∧
    q37.mixedDist = 7 ∧
    q37Xbar ∈ q37.LX ∧ q37Zbar ∈ q37.LZ ∧ wt q37Xbar = 7 ∧ wt q37Zbar = 7 ∧
    q37Xbar ⬝ᵥ q37Zbar = 1 := by sorry

end DepthOneCSS
