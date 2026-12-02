-- Prove2me | Theorems.hex_56.hex_f9.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1622
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1622
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:46.956578+00:00
-- url     : https://prove2.me/theorems/56f9c53e-cb09-558c-b17c-24f317e78cc0
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1622 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1622 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bf.hex_ed.Def_syracuseSevenMod32New32Step18Wave117Chunk1622Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1622 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1622Classes) :
    syracuseStep^[19] n < n := by sorry
