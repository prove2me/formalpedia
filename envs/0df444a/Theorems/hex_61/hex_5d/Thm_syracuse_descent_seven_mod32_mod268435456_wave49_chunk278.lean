-- Prove2me | Theorems.hex_61.hex_5d.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk278
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk278
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:29.046673+00:00
-- url     : https://prove2.me/theorems/615ddaaf-fef3-5cf1-9311-3abe96c318c6
-- title:
--   Syracuse 15-step descent, wave 49 chunk 278 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 278 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3a.hex_c5.Def_syracuseSevenMod32New32Step18Wave49Chunk278Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk278 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk278Classes) :
    syracuseStep^[19] n < n := by sorry
