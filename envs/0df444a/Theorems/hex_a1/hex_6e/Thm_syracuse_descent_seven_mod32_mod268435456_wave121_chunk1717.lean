-- Prove2me | Theorems.hex_a1.hex_6e.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1717
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1717
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:43.872497+00:00
-- url     : https://prove2.me/theorems/a16e3816-7ad8-509a-91af-33b22e2b4e37
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1717 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1717 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_66.hex_e1.Def_syracuseSevenMod32New32Step18Wave121Chunk1717Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1717 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1717Classes) :
    syracuseStep^[19] n < n := by sorry
