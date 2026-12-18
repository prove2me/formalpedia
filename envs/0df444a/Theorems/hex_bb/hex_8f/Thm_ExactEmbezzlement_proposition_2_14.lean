-- Prove2me | Theorems.hex_bb.hex_8f.Thm_ExactEmbezzlement_proposition_2_14
-- name    : ExactEmbezzlement.proposition_2_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:48.242437+00:00
-- url     : https://prove2.me/theorems/bb8fa690-b6ce-56fc-8bce-133e2bae4daf
-- title:
--   Proposition 2.14 — block form relative to $P$ (corrected: $B_{ij}\in(I-P)MP$; $P$ commutes with $W^*(\{R_{i0}\})$)
-- statement:
--   Let $(R,\psi)$ exactly embezzle $\varphi$ in $(M,H)$, $P$ the support projection of $\omega$ on $M$, $V_i=PR_{i0}^*P$. With respect to $H=PH\oplus(I-P)H$ there are $B_{ij}\in(I-P)MP$ and $C_{ij}\in(I-P)M(I-P)$ with
--   $$R_{ij}=\begin{pmatrix}\delta_{j0}V_i^*&0\\(1-\delta_{j0})B_{ij}&C_{ij}\end{pmatrix},\qquad i,j=0,\dots,d-1 .$$
--   In particular $P$ commutes with $N=W^*(\{R_{i0}\})$, and $PNP=W^*(\{PR_{i0}P\})$ as von Neumann algebras on $PH$.
--
--   Differences from the source:
--   - correction: B_ij ∈ PM(I − P) → B_ij ∈ (I − P)MP; reason: B_ij is the lower-left entry (I − P)R_ij P of the displayed matrix, which lies in (I − P)MP; PM(I − P) is the upper-right corner, shown to vanish
--   - correction: "P is a central projection in W*({R_{i0}})" → P commutes with every element of W*({R_{i0}}); reason: the proof (p. 16) shows only that PH reduces each R_{i0}; P need not lie in W*({R_{i0}}): amplifying a protocol to M ⊗ B(K), ψ ⊗ ξ, R ⊗ 1 (dim K ≥ 2) gives P = P_0 ⊗ |ξ⟩⟨ξ| ∉ W*({R_{i0}}) ⊗ 1 (DISPROOF.md); commuting is what PW*({R_{i0}})P = W*({PR_{i0}P}) uses
--   - encoding: the 2 × 2 operator matrix with respect to PH ⊕ (I − P)H → R_ij = δ_{j0}V_i^* + (1 − δ_{j0})B_ij + C_ij with V_i^* = PR_{i0}P, B_ij ∈ (I − P)MP, C_ij ∈ (I − P)M(I − P); reason: the four corners of the matrix are the compressions by P and I − P
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Proposition 2.14, p. 15 (PDF page 15)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Proposition 2.14 (arXiv:2605.22713v2, p. 15). `P` is the support projection of `ω` on `M`,
`V_i = P R_{i0}^* P`. With respect to `H = PH ⊕ (I − P)H`,
`R_ij = [[δ_{j0} V_i^*, 0], [(1 − δ_{j0}) B_ij, C_ij]]` with `B_ij ∈ (I − P)MP` and
`C_ij ∈ (I − P)M(I − P)`; `P` commutes with `N = W^*({R_{i0}})`, and `PNP = W^*({PR_{i0}P})` on `PH`. -/
theorem proposition_2_14 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (h : IsMonopartite M φ R ψ) :
    let P := supportProj (M : Set (H →L[ℂ] H)) ψ
    let V : Fin d → H →L[ℂ] H := fun i => P * star (R i φ.zero) * P
    (∀ i j, ∃ B C : H →L[ℂ] H, (∃ X ∈ M, B = (1 - P) * X * P) ∧
      (∃ X ∈ M, C = (1 - P) * X * (1 - P)) ∧
      R i j = (if j = φ.zero then star (V i) else 0) + (if j = φ.zero then 0 else B) + C) ∧
    (∀ X ∈ colAlg φ R, P * X = X * P) ∧
    compressSet (supportSubspace (M : Set (H →L[ℂ] H)) ψ) (colAlg φ R) =
      ((generated (Set.range fun i =>
        compress (supportSubspace (M : Set (H →L[ℂ] H)) ψ) (R i φ.zero)) : VonNeumannAlgebra _) :
          Set _) := by sorry

end ExactEmbezzlement
