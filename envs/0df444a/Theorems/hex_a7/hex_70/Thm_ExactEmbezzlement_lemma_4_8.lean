-- Prove2me | Theorems.hex_a7.hex_70.Thm_ExactEmbezzlement_lemma_4_8
-- name    : ExactEmbezzlement.lemma_4_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:57.329413+00:00
-- url     : https://prove2.me/theorems/a77077fe-c890-52de-9ebb-5ae6b8922ee1
-- title:
--   Lemma 4.8 — $(QN_AQ)^\prime=QN_BQ$
-- statement:
--   Let $(R,T,\psi)$ exactly embezzle $\varphi$ in $(M,M',H)$, $N_A=W^*(\{R_{i0}\})$, $N_B=W^*(\{T_{j0}\})$, $P$ and $P'$ the support projections of the marginal on $N_A$ and on $N_A'$, and $Q=PP'$. Then, in $B(QH)$,
--   $$(QN_AQ)'=QN_BQ .$$
--
--   Differences from the source:
--   - encoding: (QN_AQ)′ = QN_BQ → the commutant in B(QH) of {QXQ : X ∈ N_A} equals {QYQ : Y ∈ N_B}, QH = PH ∩ P′H; reason: compressions as operators on QH
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Lemma 4.8, p. 26 (PDF page 26)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Lemma 4.8 (arXiv:2605.22713v2, p. 26): for a bipartite protocol, `N_A = W^*({R_{i0}})`,
`N_B = W^*({T_{j0}})`, `Q = PP'` (support projections of the marginal on `N_A` and on `N_A'`):
`(QN_AQ)' = QN_BQ` (commutant in `B(QH)`). -/
theorem lemma_4_8 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (h : IsBipartite M φ R T ψ) :
    Set.centralizer (compressSet (qSubspace (colAlg φ R) ψ) (colAlg φ R)) =
      compressSet (qSubspace (colAlg φ R) ψ) (colAlg φ T) := by sorry

end ExactEmbezzlement
