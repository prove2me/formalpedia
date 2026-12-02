-- Prove2me | Theorems.hex_be.hex_c7.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk115
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk115
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:22.430969+00:00
-- url     : https://prove2.me/theorems/bec7de7d-7ec9-54e4-b998-7cbcd67955e1
-- title:
--   Syracuse 15-step descent, wave 25 chunk 115 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 115 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bf.hex_0e.Def_syracuseSevenMod32New30Step14Wave25Chunk115Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk115 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk115Classes) :
    syracuseStep^[15] n < n := by sorry
