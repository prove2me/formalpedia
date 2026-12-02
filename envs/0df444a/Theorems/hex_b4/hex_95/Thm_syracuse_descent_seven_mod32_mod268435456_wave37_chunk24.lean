-- Prove2me | Theorems.hex_b4.hex_95.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk24
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk24
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:07.990683+00:00
-- url     : https://prove2.me/theorems/b495c567-3875-5916-871d-ae8bd8b61678
-- title:
--   Syracuse 15-step descent, wave 37 chunk 24 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 24 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_36.hex_25.Def_syracuseSevenMod32New32Step18Wave37Chunk24Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk24 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk24Classes) :
    syracuseStep^[19] n < n := by sorry
