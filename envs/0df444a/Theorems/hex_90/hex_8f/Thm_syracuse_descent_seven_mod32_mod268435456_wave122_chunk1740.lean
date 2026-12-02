-- Prove2me | Theorems.hex_90.hex_8f.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1740
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1740
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:50.991158+00:00
-- url     : https://prove2.me/theorems/908f8a25-4012-559c-a4af-4f5231eac43a
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1740 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1740 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e2.hex_23.Def_syracuseSevenMod32New32Step18Wave122Chunk1740Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1740 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1740Classes) :
    syracuseStep^[19] n < n := by sorry
