-- Prove2me | Theorems.hex_6e.hex_a9.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk229
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk229
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:36.780002+00:00
-- url     : https://prove2.me/theorems/6ea92672-8c47-5297-abba-1cdad1968970
-- title:
--   Syracuse 15-step descent, wave 47 chunk 229 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 229 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4d.hex_87.Def_syracuseSevenMod32New32Step18Wave47Chunk229Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk229 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk229Classes) :
    syracuseStep^[19] n < n := by sorry
