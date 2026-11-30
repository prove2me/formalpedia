-- Prove2me | Theorems.hex_56.hex_e7.Thm_LL_XiRectFactor1129_entire_compact_zero_factorization_theorem
-- name    : LL_XiRectFactor1129.entire_compact_zero_factorization_theorem
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T16:01:11.64304+00:00
-- url     : https://prove2.me/theorems/56e7914d-bdf4-5609-b139-31b934b12724
-- title:
--   Factor an entire function over the exact zeros in a compact set
-- statement:
--   Let f be an entire complex function that is nonzero at some point, and let K be a compact subset of the complex plane. The zeros of f in K form a finite set Z. On some open neighborhood U of K, f is the product of the factors (z−ρ) raised to the analytic orders of f at ρ for ρ in Z, times a holomorphic function with no zeros on U. This statement applies to arbitrary compact sets, including sets whose boundary contains zeros.
-- source:
--   General finite-zero extraction underlying Helfgott, The ternary Goldbach problem, Part I (2019), §3.5.5, pp. 72–73. https://webusers.imj-prg.fr/~harald.helfgott/anglais/PartI.pdf. Uses Mathlib MeromorphicOn.extract_zeros_poles for the divisor factorization.

import Mathlib

open Complex Filter Set Topology
open scoped BigOperators

namespace LL_XiRectFactor1129

theorem entire_compact_zero_factorization_theorem {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∃ z : ℂ, f z ≠ 0) (K : Set ℂ) (hK : IsCompact K) :
    ∃ Z : Finset ℂ, (∀ z : ℂ, z ∈ Z ↔ z ∈ K ∧ f z = 0) ∧
      ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
          ∀ z ∈ U, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z := by sorry

end LL_XiRectFactor1129
