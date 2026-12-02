-- Prove2me | Theorems.hex_bd.hex_cd.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk304
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk304
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:25.837166+00:00
-- url     : https://prove2.me/theorems/bdcd7851-29d4-5456-bc92-d731beaa0a92
-- title:
--   Syracuse 15-step descent, wave 35 chunk 304 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 304 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_82.Def_syracuseSevenMod32New30Step14Wave35Chunk304Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk304 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk304Classes) :
    syracuseStep^[15] n < n := by sorry
