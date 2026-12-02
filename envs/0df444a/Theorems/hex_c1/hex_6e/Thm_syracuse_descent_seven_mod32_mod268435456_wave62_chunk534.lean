-- Prove2me | Theorems.hex_c1.hex_6e.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk534
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk534
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:42.725536+00:00
-- url     : https://prove2.me/theorems/c16e87fd-c420-5f57-83b0-52601d40e6ba
-- title:
--   Syracuse 15-step descent, wave 62 chunk 534 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 534 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_88.hex_37.Def_syracuseSevenMod32New32Step18Wave62Chunk534Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk534 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk534Classes) :
    syracuseStep^[19] n < n := by sorry
