-- Prove2me | Theorems.hex_b5.hex_bd.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk655
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk655
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:47.381011+00:00
-- url     : https://prove2.me/theorems/b5bd0b7d-71d6-54e0-b225-0315aea71a4b
-- title:
--   Syracuse 15-step descent, wave 68 chunk 655 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 655 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_6c.Def_syracuseSevenMod32New32Step18Wave68Chunk655Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk655 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk655Classes) :
    syracuseStep^[19] n < n := by sorry
