-- Prove2me | Theorems.hex_b5.hex_b6.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk447
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk447
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:38.125951+00:00
-- url     : https://prove2.me/theorems/b5b6dd2d-60b9-5e82-aca0-e5a59382115e
-- title:
--   Syracuse 15-step descent, wave 58 chunk 447 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 447 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9e.hex_19.Def_syracuseSevenMod32New32Step18Wave58Chunk447Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk447 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk447Classes) :
    syracuseStep^[19] n < n := by sorry
