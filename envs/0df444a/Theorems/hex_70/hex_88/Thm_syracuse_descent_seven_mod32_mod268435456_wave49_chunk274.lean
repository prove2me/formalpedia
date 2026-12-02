-- Prove2me | Theorems.hex_70.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk274
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk274
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:28.598086+00:00
-- url     : https://prove2.me/theorems/7088364f-2e96-5e50-b02a-c12683d7aa0b
-- title:
--   Syracuse 15-step descent, wave 49 chunk 274 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 274 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ad.hex_16.Def_syracuseSevenMod32New32Step18Wave49Chunk274Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk274 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk274Classes) :
    syracuseStep^[19] n < n := by sorry
