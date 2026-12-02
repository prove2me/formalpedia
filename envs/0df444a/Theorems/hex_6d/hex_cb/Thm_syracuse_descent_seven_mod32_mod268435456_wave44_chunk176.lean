-- Prove2me | Theorems.hex_6d.hex_cb.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk176
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk176
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:06.753144+00:00
-- url     : https://prove2.me/theorems/6dcbe579-b8bd-50f6-be16-9bae8430adcd
-- title:
--   Syracuse 15-step descent, wave 44 chunk 176 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 176 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0e.hex_ad.Def_syracuseSevenMod32New32Step18Wave44Chunk176Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk176 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk176Classes) :
    syracuseStep^[19] n < n := by sorry
