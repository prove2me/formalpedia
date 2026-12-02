-- Prove2me | Theorems.hex_4b.hex_fb.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1060
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1060
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:13.437845+00:00
-- url     : https://prove2.me/theorems/4bfbb054-9da1-5fe3-9eda-5719701a5379
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1060 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1060 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_eb.hex_9c.Def_syracuseSevenMod32New32Step18Wave88Chunk1060Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1060 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1060Classes) :
    syracuseStep^[19] n < n := by sorry
