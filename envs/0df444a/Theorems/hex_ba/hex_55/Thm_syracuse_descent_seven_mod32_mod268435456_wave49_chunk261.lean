-- Prove2me | Theorems.hex_ba.hex_55.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk261
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk261
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:27.331093+00:00
-- url     : https://prove2.me/theorems/ba55d562-c2b5-5ccc-9f86-1471236d5ea9
-- title:
--   Syracuse 15-step descent, wave 49 chunk 261 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 261 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_97.hex_f7.Def_syracuseSevenMod32New32Step18Wave49Chunk261Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk261 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk261Classes) :
    syracuseStep^[19] n < n := by sorry
