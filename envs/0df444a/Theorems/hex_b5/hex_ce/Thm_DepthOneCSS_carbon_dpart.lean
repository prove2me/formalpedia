-- Prove2me | Theorems.hex_b5.hex_ce.Thm_DepthOneCSS_carbon_dpart
-- name    : DepthOneCSS.carbon_dpart
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:23.803514+00:00
-- url     : https://prove2.me/theorems/b5ce17c3-d308-54dc-8845-e3538e56a34e
-- title:
--   Carbon triangle-layer partition distance — $d_{\mathrm{part}}=2$
-- statement:
--   The partition of the Carbon code into the triangles $\{1,2,12\},\{3,4,11\},\{5,6,10\},\{7,8,9\}$ has $d_{\mathrm{part}}=2$: the nontrivial logical $Z_1Z_3Z_{11}Z_{12}$ lies on the two triangles $\{1,2,12\}$ and $\{3,4,11\}$, and $\lceil d/3\rceil=2$ with $d=4$.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
-- source:
--   arXiv:2610.06730v1, Carbon triangle-layer partition distance (Section IV C, PDF 7), p. 7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_b4.hex_b5.Def_DepthOneCSS_Carbon

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Carbon triangle-layer partition distance (Sec. IV C, p. 7): the triangle layer of the Carbon
code has `d_part = 2`. The logical operator `Z1 Z3 Z11 Z12` is supported on the two triangles
`{1,2,12}` and `{3,4,11}`, and `⌈d/3⌉ = 2` with `d = 4` is a lower bound. -/
theorem carbon_dpart :
    carbon.partDist carbonTriangle = 2 ∧
    carbon.IsNontrivialLogical 0 (lab [1, 3, 11, 12]) ∧
    CSSCode.partsMet carbonTriangle (pauliSupp 0 (lab [1, 3, 11, 12] : BVec (Fin 12))) = 2 ∧
    carbon.dist = 4 := by sorry

end DepthOneCSS
