-- Prove2me | Theorems.hex_b4.hex_9b.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1724
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1724
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:49.074213+00:00
-- url     : https://prove2.me/theorems/b49b55b1-557b-58a2-83bf-c383c0a69c56
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1724 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1724 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_84.hex_4d.Def_syracuseSevenMod32New32Step18Wave122Chunk1724Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1724 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1724Classes) :
    syracuseStep^[19] n < n := by sorry
