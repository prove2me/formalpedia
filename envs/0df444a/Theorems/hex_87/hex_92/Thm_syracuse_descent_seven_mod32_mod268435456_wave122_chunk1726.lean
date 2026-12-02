-- Prove2me | Theorems.hex_87.hex_92.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1726
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1726
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:49.604913+00:00
-- url     : https://prove2.me/theorems/879226d7-419b-5b76-ba25-48297acd991f
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1726 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1726 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b8.hex_fa.Def_syracuseSevenMod32New32Step18Wave122Chunk1726Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1726 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1726Classes) :
    syracuseStep^[19] n < n := by sorry
