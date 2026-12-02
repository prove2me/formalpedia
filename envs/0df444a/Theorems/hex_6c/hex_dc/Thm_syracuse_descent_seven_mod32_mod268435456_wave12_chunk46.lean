-- Prove2me | Theorems.hex_6c.hex_dc.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk46
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk46
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:49.628535+00:00
-- url     : https://prove2.me/theorems/6cdcd932-b3fd-556a-af13-d5abaa9acbe9
-- title:
--   Syracuse 15-step descent, wave 12 chunk 46 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 46 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_76.hex_c4.Def_syracuseSevenMod32New28Step16Wave12Chunk46Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk46 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk46Classes) :
    syracuseStep^[17] n < n := by sorry
