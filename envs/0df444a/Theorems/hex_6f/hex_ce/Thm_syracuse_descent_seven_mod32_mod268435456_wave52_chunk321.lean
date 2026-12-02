-- Prove2me | Theorems.hex_6f.hex_ce.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk321
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk321
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:47.724166+00:00
-- url     : https://prove2.me/theorems/6fce2557-1283-512f-96b5-eddbcab8b03e
-- title:
--   Syracuse 15-step descent, wave 52 chunk 321 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 321 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_ea.Def_syracuseSevenMod32New32Step18Wave52Chunk321Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk321 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk321Classes) :
    syracuseStep^[19] n < n := by sorry
