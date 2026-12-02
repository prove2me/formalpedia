-- Prove2me | Theorems.hex_c8.hex_9d.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1103
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1103
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:07.958508+00:00
-- url     : https://prove2.me/theorems/c89d18b1-8688-525b-9ce6-2c09c614623a
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1103 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1103 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_6a.Def_syracuseSevenMod32New32Step18Wave91Chunk1103Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1103 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1103Classes) :
    syracuseStep^[19] n < n := by sorry
