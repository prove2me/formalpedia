-- Prove2me | Theorems.hex_49.hex_de.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk903
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk903
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:34.88496+00:00
-- url     : https://prove2.me/theorems/49dea2c4-5d86-568b-8eb5-fb2c61b393ad
-- title:
--   Syracuse 15-step descent, wave 81 chunk 903 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 903 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_1c.Def_syracuseSevenMod32New32Step18Wave81Chunk903Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk903 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk903Classes) :
    syracuseStep^[19] n < n := by sorry
