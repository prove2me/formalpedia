-- Prove2me | Theorems.hex_92.hex_52.Thm_FractionalTorusHeatTrace_dualLattice_isZLattice_and_lmin_pos
-- name    : FractionalTorusHeatTrace.dualLattice_isZLattice_and_lmin_pos
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T08:15:22.468775+00:00
-- url     : https://prove2.me/theorems/92520a05-132d-527c-a208-244493931fc0
-- title:
--   Dual lattice admissibility, covolume reciprocity, and $\ell_{\min} > 0$
-- statement:
--   Let $d \ge 1$ and let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice with dual lattice $\Lambda^* = \{k \in \mathbb{R}^d : \langle k, v\rangle \in \mathbb{Z}\ \forall v \in \Lambda\}$. Then $\Lambda^*$ is itself a discrete full-rank $\mathbb{Z}$-lattice satisfying
--
--   $$\operatorname{vol}(\mathbb{R}^d / \Lambda^*) = \operatorname{vol}(\mathbb{R}^d / \Lambda)^{-1}, \qquad \ell_{\min}(\Lambda) > 0, \qquad \ell_{\min}(\Lambda^*) > 0,$$
--
--   and $\ell_{\min}(\Lambda) \le \|v\|$ (resp. $\ell_{\min}(\Lambda^*) \le \|k\|$) for every nonzero $v \in \Lambda$ (resp. $k \in \Lambda^*$).
--
--   This foundational lemma rules out degenerate lattice inputs and guarantees that all spectral-balancing cutoffs and Gaussian remainder exponents are strictly positive.
--
--   **Formalization Note** Uses Mathlib's `IsZLattice ℝ Λ` and `ZLattice.covolume Λ volume` on `EuclideanSpace ℝ (Fin d)`.
-- source:
--   Epstein 1903 (doi:10.1007/BF01444309); Cassels, An Introduction to the Geometry of Numbers

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem dualLattice_isZLattice_and_lmin_pos
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    DiscreteTopology (dualLattice Λ) ∧
    (∀ [DiscreteTopology (dualLattice Λ)], IsZLattice ℝ (dualLattice Λ)) ∧
    torusCovolume (dualLattice Λ) = (torusCovolume Λ)⁻¹ ∧
    0 < shortestNonzeroLength Λ ∧
    0 < shortestNonzeroLength (dualLattice Λ) ∧
    (∀ v ∈ Λ, v ≠ 0 → shortestNonzeroLength Λ ≤ ‖v‖) ∧
    (∀ k ∈ dualLattice Λ, k ≠ 0 → shortestNonzeroLength (dualLattice Λ) ≤ ‖k‖) := by sorry

end FractionalTorusHeatTrace
