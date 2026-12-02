-- Prove2me | Theorems.hex_d1.hex_fd.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1669
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1669
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:22.8639+00:00
-- url     : https://prove2.me/theorems/d1fd6295-3519-50d2-a163-d710d6d11e25
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1669 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1669 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_27.hex_ef.Def_syracuseSevenMod32New32Step18Wave119Chunk1669Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1669 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1669Classes) :
    syracuseStep^[19] n < n := by sorry
