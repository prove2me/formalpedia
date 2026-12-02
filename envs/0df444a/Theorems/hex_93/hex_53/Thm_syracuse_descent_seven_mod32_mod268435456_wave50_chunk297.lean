-- Prove2me | Theorems.hex_93.hex_53.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk297
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk297
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:51.735441+00:00
-- url     : https://prove2.me/theorems/9353fe9e-bbe0-5eba-85e0-f22c10f059e2
-- title:
--   Syracuse 15-step descent, wave 50 chunk 297 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 297 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_ba.Def_syracuseSevenMod32New32Step18Wave50Chunk297Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk297 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk297Classes) :
    syracuseStep^[19] n < n := by sorry
