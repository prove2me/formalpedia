-- Prove2me | Theorems.hex_86.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk989
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk989
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:13.630697+00:00
-- url     : https://prove2.me/theorems/86f8a22f-e5a1-5dac-9ec5-47426bb52be4
-- title:
--   Syracuse 15-step descent, wave 85 chunk 989 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 989 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ad.hex_7d.Def_syracuseSevenMod32New32Step18Wave85Chunk989Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk989 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk989Classes) :
    syracuseStep^[19] n < n := by sorry
