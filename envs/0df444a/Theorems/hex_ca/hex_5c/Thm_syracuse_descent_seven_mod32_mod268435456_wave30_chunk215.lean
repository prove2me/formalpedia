-- Prove2me | Theorems.hex_ca.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk215
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk215
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:24.283331+00:00
-- url     : https://prove2.me/theorems/ca5c5fa7-1ff1-5810-bd61-5b2aecbc1c48
-- title:
--   Syracuse 15-step descent, wave 30 chunk 215 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 215 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_6e.Def_syracuseSevenMod32New30Step14Wave30Chunk215Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk215 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk215Classes) :
    syracuseStep^[15] n < n := by sorry
