-- Prove2me | Theorems.hex_52.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk962
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk962
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:34.438629+00:00
-- url     : https://prove2.me/theorems/526bc153-72b1-508f-8989-499a319442f0
-- title:
--   Syracuse 15-step descent, wave 84 chunk 962 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 962 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_e8.Def_syracuseSevenMod32New32Step18Wave84Chunk962Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk962 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk962Classes) :
    syracuseStep^[19] n < n := by sorry
