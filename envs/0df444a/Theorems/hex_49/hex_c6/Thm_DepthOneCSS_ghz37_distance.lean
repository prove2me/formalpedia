-- Prove2me | Theorems.hex_49.hex_c6.Thm_DepthOneCSS_ghz37_distance
-- name    : DepthOneCSS.ghz37_distance
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:15:01.869265+00:00
-- url     : https://prove2.me/theorems/49c63154-3660-502c-a046-c71ce99db66d
-- title:
--   Distance of lift:ghz37 — $d_Z=\min_z\gamma(z)=7$ and $d_X=7$
-- statement:
--   For the coupled code lift:ghz37 (15-qubit seed, GHZ kernel of Eq. (B2), sets of Eq. (B1), no twist): for every seed Z logical $z$ the minimum over kernel Z stabilizers $y$ of $\mathrm{wt}(Z(y)\prod_{i\in z}Z(F_i))$ equals $\gamma(z)$ of Eq. (B4); $\min_z\gamma(z)=7=d_Z$; $\bar Z=Z_{1,8,9,16,17,30,31}$ is the image of the seed logical $Z_{1,8,9}$ and a weight-seven Z logical; $d_X=7$, with the weight-seven X logical $X_{1\cdots7}$; the kernel is a stabilizer state and the sets are disjoint.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: qubits 1..15 seed, 16..37 kernel → Fin 15 ⊕ Fin 22 identified with Fin 37 by finSumFinEquiv; reason: the paper's numbering
-- source:
--   arXiv:2610.06730v1, Distance of lift:ghz37 (Appendix B 2, PDF 19), p. 19

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Distance of lift:ghz37 (Appendix B 2, pp. 19-20). For every seed Z logical `z`, the minimum
over kernel Z stabilizers `y` in Eq. (A4) is the cost `γ(z)` of Eq. (B4), and
`d_Z = min_z γ(z) = 7`; `Z̄ = Z_{1,8,9,16,17,30,31}` of Eq. (B3), the image of the seed logical
`Z_{1,8,9}`, is a weight-seven representative. `d_X = 7` by Eq. (14), with witness `X_{1…7}`. -/
theorem ghz37_distance :
    (∀ z ∈ qrm15.LZ,
      (⨅ y ∈ ghzKernel.SZ, (wt (inrVec y + zImage ghzM z) : ℕ∞)) = gammaCost z) ∧
    (⨅ z ∈ qrm15.LZ, (gammaCost z : ℕ∞)) = 7 ∧ ghz37.dZ = 7 ∧
    (fun k => zImage ghzM (lab [1, 8, 9]) (finSumFinEquiv.symm k)) = q37Zbar ∧
    q37Zbar ∈ ghz37.LZ ∧ wt q37Zbar = 7 ∧
    ghz37.dX = 7 ∧ lab [1, 2, 3, 4, 5, 6, 7] ∈ ghz37.LX ∧
    wt (lab [1, 2, 3, 4, 5, 6, 7] : BVec (Fin 37)) = 7 ∧
    ghzKernel.IsStabilizerState ∧ SetsDisjoint ghzM := by sorry

end DepthOneCSS
