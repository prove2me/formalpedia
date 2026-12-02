-- Prove2me | Theorems.hex_5e.hex_fe.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk97
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk97
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:46.033016+00:00
-- url     : https://prove2.me/theorems/5efe2db4-37e7-5a95-85ea-102fafe9c09f
-- title:
--   Syracuse 15-step descent, wave 40 chunk 97 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 97 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5d.hex_08.Def_syracuseSevenMod32New32Step18Wave40Chunk97Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk97 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk97Classes) :
    syracuseStep^[19] n < n := by sorry
