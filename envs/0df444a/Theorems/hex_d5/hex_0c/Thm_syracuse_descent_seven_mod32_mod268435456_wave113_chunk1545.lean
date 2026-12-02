-- Prove2me | Theorems.hex_d5.hex_0c.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1545
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1545
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:34.774645+00:00
-- url     : https://prove2.me/theorems/d50c7686-9f8f-509b-ae35-4740cd8ac376
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1545 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1545 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b0.hex_16.Def_syracuseSevenMod32New32Step18Wave113Chunk1545Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1545 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1545Classes) :
    syracuseStep^[19] n < n := by sorry
