-- Prove2me | Theorems.hex_c7.hex_cf.Thm_HilbertEmbedding_exists_linearIsometry_l2
-- name    : HilbertEmbedding.exists_linearIsometry_l2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:21:47.220225+00:00
-- url     : https://prove2.me/theorems/c7cf7243-faed-40d6-b0a2-ca8d23411c8e
-- title:
--   Separable Hilbert spaces embed in $\ell_2$
-- statement:
--   Let $E$ be a separable real Hilbert space (complete inner product space with a countable dense subset). Then there is a linear map
--   $$T:E\to\ell_2(\mathbb N),\qquad \|Tx\|=\|x\|\quad(x\in E).$$
--
--   This is the standard fact that a separable Hilbert space has a countable orthonormal basis, so its coordinate map is a linear isometry into $\ell_2$. It lets finite direct sums $\bigoplus_2 \ell_2$, products with $\mathbb R$, and $L_2$ spaces over finite probability spaces be identified with subspaces of $\ell_2$, as used throughout Sections 2–3 and Appendix B of the source.
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, Section 2.1 (notation: direct sums and identification of finite/infinite dimensional Hilbert spaces), p. 5; proof of Theorem 2.7, p. 9 ("L_2(Ω, ℓ_2) is isometrically isomorphic to ℓ_2")

import Mathlib

set_option autoImplicit false

namespace HilbertEmbedding

/-- Every separable real Hilbert space embeds linearly and isometrically into `ℓ²(ℕ)`. -/
theorem exists_linearIsometry_l2 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] :
    Nonempty (E →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2) := by sorry

end HilbertEmbedding
