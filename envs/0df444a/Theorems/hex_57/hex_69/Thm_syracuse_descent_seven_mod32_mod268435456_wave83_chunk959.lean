-- Prove2me | Theorems.hex_57.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk959
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk959
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:01.214188+00:00
-- url     : https://prove2.me/theorems/5769c137-57cf-5025-92e8-bcfe031bc936
-- title:
--   Syracuse 15-step descent, wave 83 chunk 959 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 959 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2a.hex_23.Def_syracuseSevenMod32New32Step18Wave83Chunk959Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk959 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk959Classes) :
    syracuseStep^[19] n < n := by sorry
