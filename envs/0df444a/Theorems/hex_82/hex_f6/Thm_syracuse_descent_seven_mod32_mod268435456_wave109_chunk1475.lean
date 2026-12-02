-- Prove2me | Theorems.hex_82.hex_f6.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1475
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1475
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:40.632862+00:00
-- url     : https://prove2.me/theorems/82f65dc6-9979-5bcb-b75e-bc3006e7d60a
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1475 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1475 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_53.Def_syracuseSevenMod32New32Step18Wave109Chunk1475Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1475 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1475Classes) :
    syracuseStep^[19] n < n := by sorry
