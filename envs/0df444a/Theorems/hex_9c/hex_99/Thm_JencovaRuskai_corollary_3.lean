-- Prove2me | Theorems.hex_9c.hex_99.Thm_JencovaRuskai_corollary_3
-- name    : JencovaRuskai.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:42.487489+00:00
-- url     : https://prove2.me/theorems/9c99a535-a74a-5b0e-a708-08eefa5eed83
-- title:
--   Corollary 3: the relative entropy $H(A,B)=\operatorname{Tr}A(\log A-\log B)$ is jointly convex
-- statement:
--   The relative entropy $H(A,B)=J_1(I,A,B)=\operatorname{Tr}A(\log A-\log B)$ (Eq. (8)) is jointly convex on the convex set of pairs of positive definite $d\times d$ matrices. No trace normalization is assumed.
--
--   Differences from the source:
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: jointly convex (concave) in A, B → ConvexOn ℝ (ConcaveOn ℝ) on the convex set of pairs of positive definite matrices; reason: the standing meaning of joint convexity (Section 1.2, p. 4)
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
--   - encoding: A^p, log A, B^{−1}, A^{it} of positive definite matrices by the spectral theorem → mpow, mlog, ginv, ipow: the continuous functional calculus cfc of Hermitian matrices; reason: on positive definite matrices cfc is the spectral-theorem matrix function used by the paper
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Corollary 3, p. 7

import Mathlib
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Corollary 3, p. 7 (PDF 32). The relative entropy
`H(A, B) = J_1(I, A, B) = Tr A (log A − log B)` (Eq. (8)) is jointly convex on pairs of positive
definite matrices. -/
theorem corollary_3 {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] :
    ConvexOn ℝ {x : Matrix n n ℂ × Matrix n n ℂ | x.1.PosDef ∧ x.2.PosDef}
      (fun x => relEntropy x.1 x.2) := by sorry

end JencovaRuskai
