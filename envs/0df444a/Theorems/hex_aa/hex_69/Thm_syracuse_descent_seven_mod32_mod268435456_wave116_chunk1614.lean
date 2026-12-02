-- Prove2me | Theorems.hex_aa.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1614
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1614
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:16.490486+00:00
-- url     : https://prove2.me/theorems/aa69336e-3677-57c1-a934-161602827b58
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1614 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1614 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_8b.Def_syracuseSevenMod32New32Step18Wave116Chunk1614Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1614 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1614Classes) :
    syracuseStep^[19] n < n := by sorry
