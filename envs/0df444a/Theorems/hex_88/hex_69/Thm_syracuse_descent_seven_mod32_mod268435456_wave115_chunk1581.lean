-- Prove2me | Theorems.hex_88.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1581
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1581
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:11.274633+00:00
-- url     : https://prove2.me/theorems/8869d80f-6adb-565c-af0c-01e4165986c4
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1581 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1581 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e5.hex_16.Def_syracuseSevenMod32New32Step18Wave115Chunk1581Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1581 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1581Classes) :
    syracuseStep^[19] n < n := by sorry
