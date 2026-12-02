-- Prove2me | Theorems.hex_59.hex_d3.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk899
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk899
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:01.322714+00:00
-- url     : https://prove2.me/theorems/59d3eba3-ce83-5e30-98a5-1eca4b96b1ad
-- title:
--   Syracuse 15-step descent, wave 80 chunk 899 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 899 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3e.hex_36.Def_syracuseSevenMod32New32Step18Wave80Chunk899Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk899 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk899Classes) :
    syracuseStep^[19] n < n := by sorry
