-- Prove2me | Theorems.hex_97.hex_41.Thm_Sublemma_MO_mo_383425
-- name    : Sublemma.MO.mo_383425
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:54.220843+00:00
-- url     : https://prove2.me/theorems/9741ec29-d71b-5cdf-a7df-5492b6369bd9
-- title:
--   MathOverflow 383425: Restricted Perron-Bremermann envelopes
-- statement:
--   # MathOverflow 383425: Restricted Perron-Bremermann envelopes
--
--   Source: https://mathoverflow.net/questions/383425
--   -- Credit: @max-otc
--
--   Let `Ω` be a (strictly pseudoconvex) domain in `ℂ^n` and let `φ : Ω → (-∞, ∞]` be upper
--   semicontinuous (`φ = φ*`; the value `-∞` is allowed). Put
--   `V(z) = sup { u(z) : u ∈ PSH(Ω), u ≤ φ, sup_Ω u < +∞ }`.
--   The question asks whether `V` is always upper semicontinuous (and hence plurisubharmonic).
--   `main` states this claim (the asker's conjecture), for every `n`, every strictly pseudoconvex
--   domain `Ω ⊆ ℂ^n` and every upper semicontinuous `φ`.
--
--   Conventions:
--   * `ℂ^n` is `EuclideanSpace ℂ (Fin n)`; functions take values in `EReal`.
--   * A strictly pseudoconvex domain is a bounded, open, connected set `Ω = {ρ < 0}` with `ρ` of
--     class `C²`, `dρ ≠ 0` on `∂Ω`, and positive definite Levi form on the complex tangent space
--     at each boundary point. The Levi form of `ρ` at `z` on `w` is
--     `(1/4) (D²ρ(w,w) + D²ρ(iw,iw))`; the positive factor `1/4` is dropped.
--     The complex tangent condition is `dρ(w) = 0` and `dρ(iw) = 0`.
--   * `u ∈ PSH(Ω)`: `u` never takes the value `+∞` on `Ω`, is upper semicontinuous on `Ω`, and
--     satisfies the sub-mean-value inequality on every closed complex disc
--     `{z + t w : |t| ≤ 1} ⊆ Ω`. The circle mean is computed as (integral of positive part) minus
--     (integral of negative part), using lower Lebesgue integrals in `ℝ≥0∞`.
--   * `φ` is upper semicontinuous on `Ω` (this is `φ = φ*`).
--   * Boundedness above of `u` means `∃ M : ℝ, ∀ z ∈ Ω, u z ≤ M`.
-- source:
--   https://mathoverflow.net/questions/383425

import Mathlib
import Definitions.hex_f0.hex_98.Def_Sublemma_Rem_mo_383425

set_option autoImplicit false

open Problem
open MeasureTheory

namespace Sublemma.MO
theorem mo_383425 : ∀ (n : ℕ) (Ω : Set (E n)) (φ : E n → EReal),
    IsStrictlyPseudoconvexDomain Ω → UpperSemicontinuousOn φ Ω →
      UpperSemicontinuousOn (V Ω φ) Ω := by sorry
end Sublemma.MO
