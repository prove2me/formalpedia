-- Prove2me | Theorems.hex_8d.hex_f6.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1557
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1557
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:35.484959+00:00
-- url     : https://prove2.me/theorems/8df67671-bd3b-5b74-b367-6dfa7d73906a
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1557 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1557 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_34.hex_5d.Def_syracuseSevenMod32New32Step18Wave113Chunk1557Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1557 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1557Classes) :
    syracuseStep^[19] n < n := by sorry
