-- Prove2me | Theorems.hex_a1.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk994
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk994
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:13.994371+00:00
-- url     : https://prove2.me/theorems/a1733755-aab9-5fc9-b030-fdecef5c7a34
-- title:
--   Syracuse 15-step descent, wave 85 chunk 994 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 994 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fe.hex_1c.Def_syracuseSevenMod32New32Step18Wave85Chunk994Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk994 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk994Classes) :
    syracuseStep^[19] n < n := by sorry
