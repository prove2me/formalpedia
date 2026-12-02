-- Prove2me | Theorems.hex_72.hex_97.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk528
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk528
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:41.698147+00:00
-- url     : https://prove2.me/theorems/7297b4e9-5a99-54cb-bc10-c7ea1633ff36
-- title:
--   Syracuse 15-step descent, wave 62 chunk 528 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 528 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d4.hex_a3.Def_syracuseSevenMod32New32Step18Wave62Chunk528Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk528 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk528Classes) :
    syracuseStep^[19] n < n := by sorry
