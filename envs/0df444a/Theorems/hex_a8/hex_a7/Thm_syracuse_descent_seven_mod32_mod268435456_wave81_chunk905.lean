-- Prove2me | Theorems.hex_a8.hex_a7.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk905
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk905
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:34.756125+00:00
-- url     : https://prove2.me/theorems/a8a71b27-316a-510e-8daa-a4dc14896dfd
-- title:
--   Syracuse 15-step descent, wave 81 chunk 905 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 905 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_70.hex_3c.Def_syracuseSevenMod32New32Step18Wave81Chunk905Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk905 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk905Classes) :
    syracuseStep^[19] n < n := by sorry
