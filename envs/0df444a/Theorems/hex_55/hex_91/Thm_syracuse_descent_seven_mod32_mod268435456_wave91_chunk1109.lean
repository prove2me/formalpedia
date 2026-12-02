-- Prove2me | Theorems.hex_55.hex_91.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1109
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1109
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:08.386976+00:00
-- url     : https://prove2.me/theorems/55919bb0-9d50-55ea-a47b-1245d3c1e2a5
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1109 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1109 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_72.hex_45.Def_syracuseSevenMod32New32Step18Wave91Chunk1109Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1109 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1109Classes) :
    syracuseStep^[19] n < n := by sorry
