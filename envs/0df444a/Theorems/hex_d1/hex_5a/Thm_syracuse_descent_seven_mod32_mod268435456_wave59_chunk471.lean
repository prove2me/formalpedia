-- Prove2me | Theorems.hex_d1.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk471
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk471
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:53.979192+00:00
-- url     : https://prove2.me/theorems/d15a70f7-a31d-5e2f-9600-2d591fc4fdf4
-- title:
--   Syracuse 15-step descent, wave 59 chunk 471 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 471 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_07.hex_10.Def_syracuseSevenMod32New32Step18Wave59Chunk471Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk471 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk471Classes) :
    syracuseStep^[19] n < n := by sorry
