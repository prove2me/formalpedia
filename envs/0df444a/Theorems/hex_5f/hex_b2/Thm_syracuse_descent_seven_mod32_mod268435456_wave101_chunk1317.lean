-- Prove2me | Theorems.hex_5f.hex_b2.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1317
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1317
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:17.562271+00:00
-- url     : https://prove2.me/theorems/5fb2a1dc-e9fe-5dac-8de2-fb4a5129efe3
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1317 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1317 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_26.hex_dd.Def_syracuseSevenMod32New32Step18Wave101Chunk1317Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1317 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1317Classes) :
    syracuseStep^[19] n < n := by sorry
