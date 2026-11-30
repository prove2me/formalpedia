-- Prove2me | Theorems.hex_4e.hex_81.Thm_NullConeFocusing_invisible_in_prepared_span
-- name    : NullConeFocusing.invisible_in_prepared_span
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:59:11.645054+00:00
-- url     : https://prove2.me/theorems/4e8101e6-a6f2-47d9-a166-823350f709fe
-- title:
--   A finite-dimensional readout with nontrivial kernel misses a dense-source vector
-- statement:
--   Let $H,V$ be complex inner-product spaces with $V$ finite dimensional. Let $D\subseteq H$ be a dense linear subspace and $L\colon H\to V$ a linear map. If $\ker L$ contains a nonzero vector, then
--
--   $$
--   D\cap\ker L\ne\{0\}.
--   $$
--
--   This transfers a finite-readout obstruction to the linear span of the actual preparations.
-- source:
--   Original Prove2Me boundary-mode result motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Appendix D.3, Eq. (D.47), https://arxiv.org/html/2611.34924v1#A4.E47.

import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter
open scoped Topology

theorem NullConeFocusing.invisible_in_prepared_span {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]  (sources : Submodule ℂ H) (dense : Dense (sources : Set H))
    (L : H →ₗ[ℂ] V) (witness : ∃ x, x ≠ 0 ∧ L x = 0) :
    ∃ x ∈ sources, x ≠ 0 ∧ L x = 0 := by sorry
