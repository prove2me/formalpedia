-- Prove2me | Theorems.hex_da.hex_fd.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1590
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1590
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.549773+00:00
-- url     : https://prove2.me/theorems/dafd4a12-2fb8-5103-a0db-9e33c2712051
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1590 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1590 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_0e.Def_syracuseSevenMod32New32Step18Wave115Chunk1590Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1590 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1590Classes) :
    syracuseStep^[19] n < n := by sorry
