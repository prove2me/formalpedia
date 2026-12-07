-- Prove2me | Theorems.hex_bc.hex_be.Thm_ExactEmbezzlement_theorem_4_4
-- name    : ExactEmbezzlement.theorem_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:33.337384+00:00
-- url     : https://prove2.me/theorems/bcbe4051-2b4b-57f2-afef-f6a4dbb543ac
-- title:
--   Theorem 4.4 — $M$ is not semifinite
-- statement:
--   If $(R,\psi)$ exactly embezzles $\varphi$ in $(M,H)$ and $\psi$ is cyclic and separating for $M$, then $M$ is not semifinite.
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Theorem 4.4, p. 25 (PDF page 25)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_db.hex_34.Def_ExactEmbezzlement_Types

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Theorem 4.4 (arXiv:2605.22713v2, p. 25): if `(R, ψ)` exactly embezzles `φ` in `(M, H)` with
`ψ` cyclic and separating for `M`, then `M` is not semifinite. -/
theorem theorem_4_4 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : IsMonopartite M φ R ψ)
    (hcyc : IsCyclic (M : Set (H →L[ℂ] H)) ψ) (hsep : IsSeparating (M : Set (H →L[ℂ] H)) ψ) :
    ¬ IsSemifinite (M : Set (H →L[ℂ] H)) := by sorry

end ExactEmbezzlement
