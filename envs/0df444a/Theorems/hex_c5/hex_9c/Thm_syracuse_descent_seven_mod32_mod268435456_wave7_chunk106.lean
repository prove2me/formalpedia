-- Prove2me | Theorems.hex_c5.hex_9c.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk106
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk106
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:36.920853+00:00
-- url     : https://prove2.me/theorems/c59ca9d2-ad9e-5ddf-b64d-0ca7aa47282c
-- title:
--   Syracuse 15-step descent, wave 7 chunk 106 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 106 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8a.hex_19.Def_syracuseSevenMod32New28Step14Wave7Chunk106Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk106 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk106Classes) :
    syracuseStep^[15] n < n := by sorry
