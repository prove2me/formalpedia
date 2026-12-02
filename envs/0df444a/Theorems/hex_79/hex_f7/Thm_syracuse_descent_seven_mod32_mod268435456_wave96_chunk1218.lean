-- Prove2me | Theorems.hex_79.hex_f7.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1218
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1218
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:45.529131+00:00
-- url     : https://prove2.me/theorems/79f7ef3c-e055-50e9-9f03-eab5334a4e7d
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1218 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1218 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ab.hex_c7.Def_syracuseSevenMod32New32Step18Wave96Chunk1218Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1218 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1218Classes) :
    syracuseStep^[19] n < n := by sorry
