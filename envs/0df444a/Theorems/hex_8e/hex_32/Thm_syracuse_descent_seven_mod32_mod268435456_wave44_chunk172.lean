-- Prove2me | Theorems.hex_8e.hex_32.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk172
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk172
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:06.274197+00:00
-- url     : https://prove2.me/theorems/8e324cf6-56f1-560a-be1d-3d00b3d980cf
-- title:
--   Syracuse 15-step descent, wave 44 chunk 172 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 172 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_42.hex_75.Def_syracuseSevenMod32New32Step18Wave44Chunk172Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk172 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk172Classes) :
    syracuseStep^[19] n < n := by sorry
