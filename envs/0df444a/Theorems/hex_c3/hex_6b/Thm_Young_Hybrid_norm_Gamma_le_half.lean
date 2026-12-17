-- Prove2me | Theorems.hex_c3.hex_6b.Thm_Young_Hybrid_norm_Gamma_le_half
-- name    : Young.Hybrid.norm_Gamma_le_half
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:20.178125+00:00
-- url     : https://prove2.me/theorems/c36b3ca9-4918-5f4c-a400-951716228008
-- title:
--   |Gamma(x + ib)| <= C |Gamma(1/2 + ib)| (1 + |b|)^{x - 1/2} for 1/4 <= x <= B
-- statement:
--   $|Γ(x + ib)| \le  C |Γ(1/2 + ib)| (1 + |b|)^{x - 1/2}$ for $1/4 \le  x \le  B$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaLarge`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaLarge.lean#L52-L105

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Complex
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_Gamma_le_half {B : ℝ} (hB : 1 / 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x b : ℝ, 1 / 4 ≤ x → x ≤ B →
      ‖Complex.Gamma (x + b * I)‖ ≤
        C * ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + b * I)‖ * (1 + |b|) ^ (x - 1 / 2) := by sorry
