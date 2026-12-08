-- Prove2me | Theorems.hex_76.hex_c1.Thm_HarrowNielsenRobust_depolarized_swap
-- name    : HarrowNielsenRobust.depolarized_swap
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:55.013682+00:00
-- url     : https://prove2.me/theorems/76c17020-c462-55e6-a9ae-f971b8797198
-- title:
--   Depolarized swap is separability-preserving but not separable (p. 11) — $\tfrac12(\mathcal D\otimes\mathcal I)\circ\mathrm{swap}+\tfrac12(\mathcal I\otimes\mathcal D)\circ\mathrm{swap}$
-- statement:
--   For systems $A$, $B$ of the same dimension $d\ge2$, the gate $\tfrac12(\mathcal D\otimes\mathcal I)\circ\mathrm{swap}+\tfrac12(\mathcal I\otimes\mathcal D)\circ\mathrm{swap}$ is separability-preserving but not separable.
--
--   Differences from the source:
--   - encoding: (D⊗I)∘swap + (I⊗D)∘swap (trace 2) → ½(D⊗I)∘swap + ½(I⊗D)∘swap; reason: SP is a class of gates (trace-preserving); separability of a map and separability-preservation of the normalized gate are invariant under positive scaling
--   - reading: swap on A, B (equal nontrivial dimensions) → A = B = ℂ^d, 2 ≤ d; reason: swap needs equal dimensions; for d = 1 the gate is the identity, which is separable
-- source:
--   arXiv:quant-ph/0301108v1, Depolarized swap is separability-preserving but not separable (p. 11), p. 11

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- arXiv:quant-ph/0301108v1, p. 11: for systems of equal dimension `d ≥ 2`, the operation
`((D ⊗ I) ∘ swap + (I ⊗ D) ∘ swap)/2` is separability-preserving but not separable. -/
theorem depolarized_swap (d : ℕ) (hd : 2 ≤ d) :
    IsSP ((1 / 2 : ℂ) • (depolA (Fin d) (Fin d) ∘ₗ adU (swapMat (Fin d))) +
      (1 / 2 : ℂ) • (depolB (Fin d) (Fin d) ∘ₗ adU (swapMat (Fin d)))) ∧
    ¬ IsSeparableOp ((1 / 2 : ℂ) • (depolA (Fin d) (Fin d) ∘ₗ adU (swapMat (Fin d))) +
      (1 / 2 : ℂ) • (depolB (Fin d) (Fin d) ∘ₗ adU (swapMat (Fin d)))) := by sorry

end HarrowNielsenRobust
