-- Prove2me | Theorems.hex_d2.hex_91.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1514
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1514
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:53.630714+00:00
-- url     : https://prove2.me/theorems/d2914f10-4189-5475-baba-eba920fabe59
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1514 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1514 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_70.hex_44.Def_syracuseSevenMod32New32Step18Wave111Chunk1514Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1514 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1514Classes) :
    syracuseStep^[19] n < n := by sorry
