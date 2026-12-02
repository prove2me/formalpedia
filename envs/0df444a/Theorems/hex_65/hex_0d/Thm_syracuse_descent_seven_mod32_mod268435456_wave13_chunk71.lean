-- Prove2me | Theorems.hex_65.hex_0d.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk71
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk71
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:34.110284+00:00
-- url     : https://prove2.me/theorems/650d6deb-4914-5085-ad2c-e3d1ec2ebdfc
-- title:
--   Syracuse 15-step descent, wave 13 chunk 71 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 71 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7c.hex_bd.Def_syracuseSevenMod32New28Step16Wave13Chunk71Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk71 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk71Classes) :
    syracuseStep^[17] n < n := by sorry
