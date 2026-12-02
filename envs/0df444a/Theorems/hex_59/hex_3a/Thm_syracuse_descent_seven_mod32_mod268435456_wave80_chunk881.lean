-- Prove2me | Theorems.hex_59.hex_3a.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk881
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk881
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:24:59.978507+00:00
-- url     : https://prove2.me/theorems/593aa135-9257-5e6b-bd7b-9caf41e585d6
-- title:
--   Syracuse 15-step descent, wave 80 chunk 881 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 881 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_12.hex_8f.Def_syracuseSevenMod32New32Step18Wave80Chunk881Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk881 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk881Classes) :
    syracuseStep^[19] n < n := by sorry
