-- Prove2me | Theorems.hex_8f.hex_62.Thm_Young_Hybrid_deltaFac_sep
-- name    : Young.Hybrid.deltaFac_sep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:46.480379+00:00
-- url     : https://prove2.me/theorems/8f623904-668f-56ed-8ce4-ac4df8b14f4b
-- title:
--   The delta-factor separated
-- statement:
--   **The $\delta $-factor separated.** For $Re s > 0$ and nonzero $k, x_1, x_2, y_1, y_2$, with $a = k x_1 x_2$, $b = k y_1 y_2$: $\delta _{k x_1x_2y_1y_2}^{(c)}(s) = \delta _a \delta _b Σ_{T \subseteq  P(a) \cap  P(b)} \prod _{p \in  T} (\delta _p(s)^{-1} - 1)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DeltaSep`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DeltaSep.lean#L70-L82

import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.deltaFac_sep {c k x₁ x₂ y₁ y₂ : ℕ} {s : ℂ} (hs : 0 < s.re) (hk : k ≠ 0) (hx₁ : x₁ ≠ 0)
    (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    deltaFac c (k * (x₁ * x₂ * y₁ * y₂)) s =
      deltaFac c (k * x₁ * x₂) s * deltaFac c (k * y₁ * y₂) s *
        ∑ T ∈ ((k * x₁ * x₂).primeFactors ∩ (k * y₁ * y₂).primeFactors).powerset,
          ∏ p ∈ T, ((deltaLoc c s p)⁻¹ - 1) := by sorry
