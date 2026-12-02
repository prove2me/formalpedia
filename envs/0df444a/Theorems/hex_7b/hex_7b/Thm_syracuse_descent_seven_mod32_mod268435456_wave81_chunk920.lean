-- Prove2me | Theorems.hex_7b.hex_7b.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk920
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk920
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:35.665521+00:00
-- url     : https://prove2.me/theorems/7b7b2318-9589-5f10-96e6-a584eff6e4fe
-- title:
--   Syracuse 15-step descent, wave 81 chunk 920 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 920 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_69.hex_97.Def_syracuseSevenMod32New32Step18Wave81Chunk920Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk920 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk920Classes) :
    syracuseStep^[19] n < n := by sorry
