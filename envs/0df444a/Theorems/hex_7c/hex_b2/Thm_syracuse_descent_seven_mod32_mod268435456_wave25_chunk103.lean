-- Prove2me | Theorems.hex_7c.hex_b2.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk103
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk103
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:21.395185+00:00
-- url     : https://prove2.me/theorems/7cb26a30-6059-5ea1-a337-136e7974166a
-- title:
--   Syracuse 15-step descent, wave 25 chunk 103 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 103 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d1.hex_5d.Def_syracuseSevenMod32New30Step14Wave25Chunk103Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk103 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk103Classes) :
    syracuseStep^[15] n < n := by sorry
