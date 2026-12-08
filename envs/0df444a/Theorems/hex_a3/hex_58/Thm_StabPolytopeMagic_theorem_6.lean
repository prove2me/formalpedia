-- Prove2me | Theorems.hex_a3.hex_58.Thm_StabPolytopeMagic_theorem_6
-- name    : StabPolytopeMagic.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:27.374405+00:00
-- url     : https://prove2.me/theorems/a358f630-99d4-5a83-813e-2309381b9879
-- title:
--   Theorem 6 — the number of facets of $\mathrm{STAB}_n$ satisfies $\exp[\Omega(d^2/\log^2 d)]\le F_d\le\exp[O(d^2\log^2 d)]$
-- statement:
--   **Theorem 6 (Facet complexity).** Let $d=2^n$. The number $F_d$ of facets of the $n$-qubit stabilizer polytope satisfies
--   $$\exp\Big[\Omega\Big(\frac{d^2}{\log^2 d}\Big)\Big]\le F_d\le\exp\big[O(d^2\log^2 d)\big]\qquad(17).$$
--   Explicitly, there are $c,C>0$ such that for every $n\ge1$, $\exp(c\,d^2/(\log d)^2)\le F_d\le\exp(C\,d^2(\log d)^2)$. Here a facet is a face of dimension $d^2-2$ of the polytope in its $(d^2-1)$-dimensional ambient space.
--
--   Differences from the source:
--   - encoding: facets of STAB_n in the (d²−1)-dimensional affine space of trace-one Hermitian operators → facets of K_n = STAB_n − I/d in Pauli coordinates: nonempty exposed faces whose affine span has dimension d² − 2, counted by Set.ncard; reason: translation by I/d and the isometric Pauli coordinates preserve the face lattice (p. 10: "translation preserves the face lattice")
--   - reading: Eq. (17) with O(·)/Ω(·) ("constants independent of the system size", p. 2) → explicit constants c, C > 0 chosen before n, with the bounds for every n ≥ 1; reason: the paper's asymptotic convention (p. 2); all quantities are positive and finite for n ≥ 1, so the uniform form is equivalent to the eventual one
--   - encoding: log d, log² d → Real.log d (natural logarithm) and (Real.log d)^2; reason: the base of the logarithm only changes the constants; log² d is the square of log d (page image)
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Theorem 6, p. 5

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Theorem 6 (Facet complexity), arXiv:2609.03944v3, p. 5. Let `d = 2^n`. The number `F_d` of facets
of the `n`-qubit stabilizer polytope satisfies `exp[Ω(d²/log² d)] ≤ F_d ≤ exp[O(d² log² d)]`
(Eq. (17)). Facets are counted for the centred polytope `K_n` in the `(d² − 1)`-dimensional
traceless Hermitian space (translation by `I/d` preserves the face lattice). -/
theorem theorem_6 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Real.exp (c * ((2 : ℝ) ^ n) ^ 2 / (Real.log ((2 : ℝ) ^ n)) ^ 2) ≤ (facetCount (K n) : ℝ) ∧
      (facetCount (K n) : ℝ) ≤
        Real.exp (C * ((2 : ℝ) ^ n) ^ 2 * (Real.log ((2 : ℝ) ^ n)) ^ 2) := by sorry

end StabPolytopeMagic
