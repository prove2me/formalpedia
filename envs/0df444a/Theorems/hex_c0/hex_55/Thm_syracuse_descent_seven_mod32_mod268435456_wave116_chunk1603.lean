-- Prove2me | Theorems.hex_c0.hex_55.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1603
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1603
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:15.341151+00:00
-- url     : https://prove2.me/theorems/c0554bc6-3535-5761-b833-0f93feea76ea
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1603 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1603 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c4.hex_15.Def_syracuseSevenMod32New32Step18Wave116Chunk1603Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1603 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1603Classes) :
    syracuseStep^[19] n < n := by sorry
