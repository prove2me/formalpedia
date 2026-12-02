-- Prove2me | Theorems.hex_67.hex_56.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1101
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1101
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:07.781355+00:00
-- url     : https://prove2.me/theorems/67567dbf-fa1c-55dc-9453-fb1ba19ab114
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1101 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1101 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_26.Def_syracuseSevenMod32New32Step18Wave91Chunk1101Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1101 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1101Classes) :
    syracuseStep^[19] n < n := by sorry
