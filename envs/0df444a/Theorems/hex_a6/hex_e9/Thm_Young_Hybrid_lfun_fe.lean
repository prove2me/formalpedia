-- Prove2me | Theorems.hex_a6.hex_e9.Thm_Young_Hybrid_lfun_fe
-- name    : Young.Hybrid.lfun_fe
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:32.923058+00:00
-- url     : https://prove2.me/theorems/a6e90eb5-61a3-5dac-bf5e-2013dc9af688
-- title:
--   The asymmetric functional equation (4.41)
-- statement:
--   **The asymmetric functional equation (4.41)**: for $\chi $ primitive and even mod $N$, $Re s > 0$, and $N \ne  1$ or $Re s \ne  1$: $L(1 - s - ir, \chi ) L(1 - s + ir, \chi ̄) = N^{2s-1} \gamma _s(r) L(s + ir, \chi ̄) L(s - ir, \chi )$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunEq`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunEq.lean#L62-L102

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Complex DirichletCharacter
open Young
open Young.Hybrid
variable {N : ℕ} [NeZero N]

theorem Young.Hybrid.lfun_fe {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (he : χ.Even) {s : ℂ}
    (hs : 0 < s.re) (hN : N ≠ 1 ∨ s.re ≠ 1) (r : ℝ) :
    LFunction χ (1 - s - r * I) * LFunction χ⁻¹ (1 - s + r * I) =
      (N : ℂ) ^ (2 * s - 1) * gammaFac s r *
        (LFunction χ⁻¹ (s + r * I) * LFunction χ (s - r * I)) := by sorry
