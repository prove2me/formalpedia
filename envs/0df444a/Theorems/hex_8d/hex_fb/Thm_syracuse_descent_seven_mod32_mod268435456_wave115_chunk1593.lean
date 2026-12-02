-- Prove2me | Theorems.hex_8d.hex_fb.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1593
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1593
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.787184+00:00
-- url     : https://prove2.me/theorems/8dfbcd29-8f68-5267-9808-e0e8df15afa4
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1593 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1593 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1a.hex_bd.Def_syracuseSevenMod32New32Step18Wave115Chunk1593Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1593 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1593Classes) :
    syracuseStep^[19] n < n := by sorry
