-- Prove2me | Theorems.hex_90.hex_4e.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk279
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk279
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:53.168778+00:00
-- url     : https://prove2.me/theorems/904e26f7-c785-561c-873d-3ccdd3523751
-- title:
--   Syracuse 15-step descent, wave 33 chunk 279 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 279 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_6c.Def_syracuseSevenMod32New30Step14Wave33Chunk279Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk279 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk279Classes) :
    syracuseStep^[15] n < n := by sorry
