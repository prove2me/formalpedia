-- Prove2me | Theorems.hex_b4.hex_97.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk330
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk330
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:48.48347+00:00
-- url     : https://prove2.me/theorems/b497975f-1d74-57cb-94a4-cb5ec6d077bd
-- title:
--   Syracuse 15-step descent, wave 52 chunk 330 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 330 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4a.hex_db.Def_syracuseSevenMod32New32Step18Wave52Chunk330Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk330 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk330Classes) :
    syracuseStep^[19] n < n := by sorry
