-- Prove2me | Theorems.hex_6e.hex_c3.Thm_HKOT23_GKKT_quarter_net_operator_bound
-- name    : HKOT23.GKKT.quarter_net_operator_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:26.354774+00:00
-- url     : https://prove2.me/theorems/6ec32f2c-364a-5a4d-850f-f29267003bd8
-- title:
--   A quarter-net controls the norm of a Hermitian matrix
-- statement:
--   Let $d\ge1$, let $A\in\mathbb C^{d\times d}$ be Hermitian, and let $N$ be a subset of the complex Euclidean unit sphere such that every unit vector is within distance $1/4$ of some $z\in N$. If $M\in\mathbb R$ satisfies
--   $$|\operatorname{Re}\langle z,Az\rangle|\le M\quad(z\in N),$$
--   then $\|A\|_{\rm op}\le2M$. This turns simultaneous scalar bounds on a sphere net into an operator norm estimate.
-- source:
--   Local Lean source: `Solutions/HKOT23QuarterNet.lean`, lines 49–70 (module `Solutions.HKOT23QuarterNet`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Mathlib
import Theorems.hex_d5.hex_25.Thm_HKOT23_GKKT_unit_quadratic_perturbation
import Theorems.hex_98.hex_4f.Thm_HKOT23_TraceMoments_operator_norm_eigenvalues
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.quarter_net_operator_bound {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (N : Set (EuclideanSpace ℂ (Fin d)))
    (hunit : ∀ z ∈ N, ‖z‖=1)
    (hcover : ∀ y : EuclideanSpace ℂ (Fin d), ‖y‖=1 → ∃ z ∈ N, ‖y-z‖ ≤ 1/4)
    (M : ℝ) (hM : ∀ z ∈ N, |(inner ℂ z ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) z)).re| ≤ M) :
    ‖A‖ ≤ 2*M := by sorry
