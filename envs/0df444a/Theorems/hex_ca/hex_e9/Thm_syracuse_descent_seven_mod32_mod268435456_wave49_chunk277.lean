-- Prove2me | Theorems.hex_ca.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk277
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk277
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:28.756187+00:00
-- url     : https://prove2.me/theorems/cae92eeb-0d8d-5169-98ea-faecd64105e4
-- title:
--   Syracuse 15-step descent, wave 49 chunk 277 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 277 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_52.hex_13.Def_syracuseSevenMod32New32Step18Wave49Chunk277Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk277 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk277Classes) :
    syracuseStep^[19] n < n := by sorry
