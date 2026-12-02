-- Prove2me | Theorems.hex_73.hex_da.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk30
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk30
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:08.368213+00:00
-- url     : https://prove2.me/theorems/73da17d0-0080-590c-b6c3-9ec112383ca2
-- title:
--   Syracuse 15-step descent, wave 37 chunk 30 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 30 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_34.hex_20.Def_syracuseSevenMod32New32Step18Wave37Chunk30Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk30 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk30Classes) :
    syracuseStep^[19] n < n := by sorry
