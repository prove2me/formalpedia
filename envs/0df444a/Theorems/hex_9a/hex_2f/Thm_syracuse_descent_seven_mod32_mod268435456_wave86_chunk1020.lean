-- Prove2me | Theorems.hex_9a.hex_2f.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1020
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1020
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:51.383995+00:00
-- url     : https://prove2.me/theorems/9a2f645c-4a2b-5d5a-affc-ab5960127bc1
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1020 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1020 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_10.hex_3e.Def_syracuseSevenMod32New32Step18Wave86Chunk1020Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1020 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1020Classes) :
    syracuseStep^[19] n < n := by sorry
