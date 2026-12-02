-- Prove2me | Theorems.hex_82.hex_7e.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk569
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk569
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:45.329264+00:00
-- url     : https://prove2.me/theorems/827eff36-9fef-5302-92db-5e7bd75a9ba4
-- title:
--   Syracuse 15-step descent, wave 64 chunk 569 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 569 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_98.hex_12.Def_syracuseSevenMod32New32Step18Wave64Chunk569Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk569 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk569Classes) :
    syracuseStep^[19] n < n := by sorry
