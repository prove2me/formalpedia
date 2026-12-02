-- Prove2me | Theorems.hex_7b.hex_54.Thm_HKOT23_GKKT_pls_threshold_exists
-- name    : HKOT23.GKKT.pls_threshold_exists
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:21.925597+00:00
-- url     : https://prove2.me/theorems/7b54d299-8a19-58d0-9a8d-652595989648
-- title:
--   Existence of a nonnegative spectral clipping threshold
-- statement:
--   Let $I$ be a finite index set and let $\lambda_i\in\mathbb R$ satisfy $\sum_{i\in I}\lambda_i=1$. There exists a real number $x\ge0$ such that
--   $$\sum_{i\in I}\max(0,\lambda_i-x)=1.$$
--
--   This provides the scalar threshold that clips and shifts the spectrum in projected least-squares reconstruction.
-- source:
--   Local proved source: [Solutions/HKOT23PLSThreshold.lean, lines 7–30](/home/krivi/internship/lean/Solutions/HKOT23PLSThreshold.lean:7) (source module Solutions.HKOT23PLSThreshold). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.pls_threshold_exists {I : Type*} [Fintype I] (eigenvalues : I → ℝ)
    (htrace : ∑ i, eigenvalues i=1) :
    ∃ x : ℝ, 0 ≤ x ∧ ∑ i, max 0 (eigenvalues i-x)=1 := by sorry
