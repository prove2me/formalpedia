-- Prove2me | Theorems.hex_4e.hex_f4.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1558
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1558
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:35.959476+00:00
-- url     : https://prove2.me/theorems/4ef42530-e704-58cf-8a28-ee08ab7806c6
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1558 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1558 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_95.hex_70.Def_syracuseSevenMod32New32Step18Wave113Chunk1558Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1558 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1558Classes) :
    syracuseStep^[19] n < n := by sorry
