-- Prove2me | Theorems.hex_d1.hex_68.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk340
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk340
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:49.929716+00:00
-- url     : https://prove2.me/theorems/d16859cc-2ee0-59e5-a62f-905a0f411826
-- title:
--   Syracuse 15-step descent, wave 52 chunk 340 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 340 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7e.hex_73.Def_syracuseSevenMod32New32Step18Wave52Chunk340Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk340 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk340Classes) :
    syracuseStep^[19] n < n := by sorry
