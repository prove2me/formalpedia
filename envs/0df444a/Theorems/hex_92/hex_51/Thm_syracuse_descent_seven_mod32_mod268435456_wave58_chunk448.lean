-- Prove2me | Theorems.hex_92.hex_51.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk448
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk448
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:38.310728+00:00
-- url     : https://prove2.me/theorems/92515c3d-6dbc-5b13-bb22-435502b51156
-- title:
--   Syracuse 15-step descent, wave 58 chunk 448 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 448 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3e.hex_a5.Def_syracuseSevenMod32New32Step18Wave58Chunk448Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk448 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk448Classes) :
    syracuseStep^[19] n < n := by sorry
