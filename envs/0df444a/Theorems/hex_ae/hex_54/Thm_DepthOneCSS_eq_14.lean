-- Prove2me | Theorems.hex_ae.hex_54.Thm_DepthOneCSS_eq_14
-- name    : DepthOneCSS.eq_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:18:14.499984+00:00
-- url     : https://prove2.me/theorems/ae546134-974b-5928-9fac-15974db3edf2
-- title:
--   Eq. (14) — exact distances of an untwisted coupling with a kernel without logical qubits
-- statement:
--   Let $S$ be a positive CSS code, $K$ a kernel without logical qubits ($K_X=K_Z^\perp$), $N=0$ and $M$ arbitrary. Then
--   $$d_Z(Q)=\min_{Z(z)\in L_Z(S),\ Z(y)\in G_Z(K)}\mathrm{wt}\Big(Z(y)\prod_{i\in z}Z(F_i)\Big)$$
--   for every $M$, and if moreover the sets $F_i$ are disjoint, $d_X(Q)=d_X(S)$.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: kernel without logical qubits → K.IsStabilizerState: K_X = K_Z^⊥; reason: the paper's definition (p. 6)
--   - encoding: Z(y) ∏_{i∈z} Z(F_i) with y ∈ G_Z(K) → support inrVec y + zImage M z, y ∈ K_Z; reason: the Z-type stabilizer group is the span K_Z
-- source:
--   arXiv:2610.06730v1, Eq. (14) (Section IV B, PDF 7), p. 7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Eq. (14) (Sec. IV B, p. 7; Appendix A 2, p. 15). For an untwisted coupling (`N = 0`) and a
kernel without logical qubits (`K_X = K_Z^⊥`):
`d_Z = min_{Z(z) ∈ L_Z(S), Z(y) ∈ G_Z(K)} wt(Z(y) ∏_{i ∈ z} Z(F_i))` for every `M`, and, when the
sets `F_i` are disjoint, `d_X = d_X(S)`. -/
theorem eq_14 {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) :
    (SetsDisjoint M → (coupledCode S K M 0).dX = S.dX) ∧
    (coupledCode S K M 0).dZ = ⨅ z ∈ S.LZ, ⨅ y ∈ K.SZ, (wt (inrVec y + zImage M z) : ℕ∞) := by sorry

end DepthOneCSS
