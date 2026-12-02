-- Prove2me | Theorems.hex_a6.hex_ad.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk714
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk714
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:30.80592+00:00
-- url     : https://prove2.me/theorems/a6adf453-4441-5500-958a-cea9a913a883
-- title:
--   Syracuse 15-step descent, wave 71 chunk 714 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 714 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_64.hex_06.Def_syracuseSevenMod32New32Step18Wave71Chunk714Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk714 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk714Classes) :
    syracuseStep^[19] n < n := by sorry
