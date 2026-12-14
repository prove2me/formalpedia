-- Prove2me | Theorems.hex_53.hex_4e.Thm_DepthOneCSS_eq_20
-- name    : DepthOneCSS.eq_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:15.431518+00:00
-- url     : https://prove2.me/theorems/534e7a33-c0e4-5909-9c87-ce6b6fbba0ca
-- title:
--   Eq. (20) — untwisted, disjoint, no kernel logicals: $d_{\mathrm{part}}(Q;\{F_i\})=d(S)$
-- statement:
--   When the coupling is untwisted ($N=0$), the sets $F_i$ are disjoint and the kernel has no logical qubits, the partition into the sets $F_i$ with singletons for the other kernel qubits has $d_{\mathrm{part}}(Q;\{F_i\})=d(S)$. In particular, if $d_Z(S)=3$, arbitrary errors on two parts of this partition are not correctable: the parity layer cannot correct two faulty gates, however large the code distance.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: a partition B of the qubits → a part-label function B : qubits → β (parts = fibres); reason: every partition is the fibre partition of its label map
--   - reading: arbitrary faults on s parts are (always) correctable → the Knill–Laflamme conditions P E†F P = c_{E,F} P hold for all operators E, F supported on the union of at most s parts (written with matrix elements between code vectors); reason: the quantum error-correction conditions the paper invokes (Appendix A 4)
-- source:
--   arXiv:2610.06730v1, Eq. (20) (Section IV C, PDF 8), p. 8

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Eq. (20) (Sec. IV C, p. 8; Appendix A 4, p. 17). When the coupling is untwisted, the sets
`F_i` are disjoint and the kernel has no logical qubits, the partition into the sets `F_i` (with
singletons for the other kernel qubits) has exactly the distance of the seed,
`d_part(Q; {F_i}) = d(S)`. In particular, a seed with `d_Z(S) = 3` gives a parity layer that
cannot correct two faulty gates, however large the code distance. -/
theorem eq_20 {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (hdisj : SetsDisjoint M) :
    (coupledCode S K M 0).partDist (partitionF M) = S.dist ∧
    (S.dZ = 3 → ¬ KLCorrectable (coupledCode S K M 0) (errorsOnParts (partitionF M) 2)) := by sorry

end DepthOneCSS
