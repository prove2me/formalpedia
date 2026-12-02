-- Prove2me | Theorems.hex_9c.hex_fe.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk167
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk167
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:06.135398+00:00
-- url     : https://prove2.me/theorems/9cfe1e7c-e079-5ec5-99ad-58d493697340
-- title:
--   Syracuse 15-step descent, wave 44 chunk 167 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 167 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_01.hex_70.Def_syracuseSevenMod32New32Step18Wave44Chunk167Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk167 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk167Classes) :
    syracuseStep^[19] n < n := by sorry
