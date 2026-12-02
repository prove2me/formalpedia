-- Prove2me | Theorems.hex_b6.hex_09.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk644
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk644
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:46.777272+00:00
-- url     : https://prove2.me/theorems/b6096903-998e-577f-b5ae-654716d8ae3b
-- title:
--   Syracuse 15-step descent, wave 68 chunk 644 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 644 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_e8.Def_syracuseSevenMod32New32Step18Wave68Chunk644Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk644 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk644Classes) :
    syracuseStep^[19] n < n := by sorry
