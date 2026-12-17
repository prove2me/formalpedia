-- Prove2me | Theorems.hex_ad.hex_f8.Thm_Young_Hybrid_rootNumber_mul_inv
-- name    : Young.Hybrid.rootNumber_mul_inv
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:58.189804+00:00
-- url     : https://prove2.me/theorems/adf8717e-61b0-51cf-a7d6-7936c73f149b
-- title:
--   The root numbers of chi and chi multiply to 1
-- statement:
--   The root numbers of $\chi $ and $\chi ̄$ multiply to $1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunEq`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunEq.lean#L37-L56

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Complex DirichletCharacter
open Young
open Young.Hybrid
variable {N : ℕ} [NeZero N]

theorem Young.Hybrid.rootNumber_mul_inv {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    rootNumber χ * rootNumber χ⁻¹ = 1 := by sorry
