-- Prove2me | Theorems.hex_4a.hex_06.Thm_Young_Hybrid_Gamma_quot_le_large
-- name    : Young.Hybrid.Gamma_quot_le_large
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:44.776949+00:00
-- url     : https://prove2.me/theorems/4a0646e9-7da4-55d3-9207-a966d2a7ed83
-- title:
--   For 1/2 <= sigma <= A
-- statement:
--   For $1/2 \le  \sigma  \le  A$: $|Γ(\sigma /2 + ib)| / |Γ((1-\sigma )/2 + ib)| \le  C (1 + |b|)^{\sigma  - 1/2}$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaLarge`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaLarge.lean#L107-L165

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Complex
open Young
open Young.Hybrid

theorem Young.Hybrid.Gamma_quot_le_large {A : ℝ} (hA : 1 / 2 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ b : ℝ, 1 / 2 ≤ σ → σ ≤ A →
      ‖Complex.Gamma ((σ / 2 : ℝ) + b * I)‖ / ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + b * I)‖ ≤
        C * (1 + |b|) ^ (σ - 1 / 2) := by sorry
