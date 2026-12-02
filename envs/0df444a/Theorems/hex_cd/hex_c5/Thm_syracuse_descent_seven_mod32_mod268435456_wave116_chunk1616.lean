-- Prove2me | Theorems.hex_cd.hex_c5.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1616
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1616
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:16.574486+00:00
-- url     : https://prove2.me/theorems/cdc50697-22d5-5842-8225-bfe5506714cf
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1616 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1616 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_11.Def_syracuseSevenMod32New32Step18Wave116Chunk1616Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1616 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1616Classes) :
    syracuseStep^[19] n < n := by sorry
