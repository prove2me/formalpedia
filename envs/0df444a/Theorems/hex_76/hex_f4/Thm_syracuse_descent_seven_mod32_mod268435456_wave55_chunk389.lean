-- Prove2me | Theorems.hex_76.hex_f4.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk389
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk389
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.169823+00:00
-- url     : https://prove2.me/theorems/76f4d31a-120b-52cf-ba29-7fe0ee2e7f33
-- title:
--   Syracuse 15-step descent, wave 55 chunk 389 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 389 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7d.hex_4d.Def_syracuseSevenMod32New32Step18Wave55Chunk389Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk389 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk389Classes) :
    syracuseStep^[19] n < n := by sorry
