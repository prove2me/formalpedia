-- Prove2me | Theorems.hex_5a.hex_4e.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk954
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk954
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:00.954158+00:00
-- url     : https://prove2.me/theorems/5a4ec3a9-8877-576c-8089-7b261866d72e
-- title:
--   Syracuse 15-step descent, wave 83 chunk 954 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 954 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f0.hex_0d.Def_syracuseSevenMod32New32Step18Wave83Chunk954Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk954 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk954Classes) :
    syracuseStep^[19] n < n := by sorry
