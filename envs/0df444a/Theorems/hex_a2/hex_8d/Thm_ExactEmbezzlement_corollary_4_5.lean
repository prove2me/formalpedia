-- Prove2me | Theorems.hex_a2.hex_8d.Thm_ExactEmbezzlement_corollary_4_5
-- name    : ExactEmbezzlement.corollary_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:56.043504+00:00
-- url     : https://prove2.me/theorems/a28df2b0-ab10-587a-8d59-4300b8eb10ba
-- title:
--   Corollary 4.5 — $QMQ$ is of type III
-- statement:
--   If $(R,\psi)$ is a monopartite exact embezzlement protocol in $(M,H)$, $P$ and $P'$ are the support projections of the marginals of $\psi$ on $M$ and $M'$, and $Q=PP'$, then the compressed algebra $QMQ$ on $QH$ is of type III.
--
--   Differences from the source:
--   - encoding: QMQ → the set of compressions QXQ (X ∈ M) as operators on QH = PH ∩ P′H; reason: P and P′ commute
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Corollary 4.5, p. 25 (PDF page 25)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_db.hex_34.Def_ExactEmbezzlement_Types

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Corollary 4.5 (arXiv:2605.22713v2, p. 25): for a monopartite protocol `(R, ψ)` in `(M, H)`,
with `Q = PP'` (support projections of the marginals on `M` and `M'`), `QMQ` (on `QH`) is of
type III. -/
theorem corollary_4_5 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : IsMonopartite M φ R ψ) :
    IsTypeIII (compressSet (qSubspace M ψ) M) := by sorry

end ExactEmbezzlement
