-- Prove2me | Theorems.hex_d9.hex_ab.Thm_StabPolytopeMagic_theorem_2
-- name    : StabPolytopeMagic.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:49.713219+00:00
-- url     : https://prove2.me/theorems/d9abbd08-71c0-5089-9bfb-35ea261b9678
-- title:
--   Theorem 2 — volume radius $\Omega(1/d)\le\mathrm{vrad}(K_n)\le O(\log d/d)$
-- statement:
--   **Theorem 2 (Volume radius).** Let $d=2^n$. The volume radius of the $n$-qubit centred stabilizer polytope satisfies
--   $$\Omega\Big(\frac1d\Big)\le\mathrm{vrad}(K_n)\le O\Big(\frac{\log d}{d}\Big)\qquad(7).$$
--   Explicitly, there are $c,C>0$ with $c/d\le\mathrm{vrad}(K_n)\le C\log d/d$ for every $n\ge1$, the volume being the $(d^2-1)$-dimensional volume in the traceless Hermitian space.
--
--   Differences from the source:
--   - encoding: geometry (balls, inradius, polar, volume, gauge, Gaussian vectors, facets) in the (d²−1)-dimensional real space of traceless Hermitian operators with the Hilbert–Schmidt inner product → the same objects in Coord n = EuclideanSpace ℝ {σ ≠ I} through the normalized Pauli coordinates X ↦ (Re Tr(P_σ X)/√d)_{σ≠I}; reason: this coordinate map is a linear isometry of the traceless Hermitian space onto ℝ^{d²−1} (Pauli orthogonality Tr(P_σP_τ) = dδ_{στ}), so every metric, volume-ratio, polar and face notion is transported unchanged
--   - reading: Eq. (7) with O(·)/Ω(·) ("constants independent of the system size", p. 2) → explicit constants c, C > 0 chosen before n, with the bounds for every n ≥ 1; reason: the paper's asymptotic convention (p. 2); all quantities are positive and finite for n ≥ 1, so the uniform form is equivalent to the eventual one
--   - encoding: log d, log² d → Real.log d (natural logarithm) and (Real.log d)^2; reason: the base of the logarithm only changes the constants; log² d is the square of log d (page image)
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Theorem 2, p. 3

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Theorem 2 (Volume radius), arXiv:2609.03944v3, p. 3. Let `d = 2^n`. The volume radius of the
`n`-qubit centred stabilizer polytope satisfies `Ω(1/d) ≤ vrad(K_n) ≤ O(log d / d)` (Eq. (7)). -/
theorem theorem_2 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c / (2 : ℝ) ^ n ≤ vrad (K n) ∧
      vrad (K n) ≤ C * Real.log ((2 : ℝ) ^ n) / (2 : ℝ) ^ n := by sorry

end StabPolytopeMagic
