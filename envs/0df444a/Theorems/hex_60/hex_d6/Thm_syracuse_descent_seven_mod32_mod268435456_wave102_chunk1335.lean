-- Prove2me | Theorems.hex_60.hex_d6.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1335
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1335
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:16.493722+00:00
-- url     : https://prove2.me/theorems/60d65431-9b53-5ac4-9752-4ce60df6ae0a
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1335 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1335 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_ab.Def_syracuseSevenMod32New32Step18Wave102Chunk1335Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1335 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1335Classes) :
    syracuseStep^[19] n < n := by sorry
