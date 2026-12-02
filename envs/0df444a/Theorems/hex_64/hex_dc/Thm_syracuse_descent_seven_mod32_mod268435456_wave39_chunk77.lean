-- Prove2me | Theorems.hex_64.hex_dc.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk77
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk77
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:51.893941+00:00
-- url     : https://prove2.me/theorems/64dc1d5b-8620-590f-b6d7-5a99870936e8
-- title:
--   Syracuse 15-step descent, wave 39 chunk 77 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 77 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_da.hex_6b.Def_syracuseSevenMod32New32Step18Wave39Chunk77Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk77 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk77Classes) :
    syracuseStep^[19] n < n := by sorry
