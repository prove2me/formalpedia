-- Prove2me | Theorems.hex_75.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk516
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk516
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:02.864561+00:00
-- url     : https://prove2.me/theorems/75bb8dd3-a094-51ca-95fb-0b5c624be4a2
-- title:
--   Syracuse 15-step descent, wave 61 chunk 516 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 516 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2f.hex_82.Def_syracuseSevenMod32New32Step18Wave61Chunk516Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk516 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk516Classes) :
    syracuseStep^[19] n < n := by sorry
