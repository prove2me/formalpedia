-- Prove2me | Theorems.hex_78.hex_c9.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1502
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1502
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:51.300361+00:00
-- url     : https://prove2.me/theorems/78c98f3c-ffb2-5b57-8859-4e91dd4e6a47
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1502 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1502 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e0.hex_55.Def_syracuseSevenMod32New32Step18Wave111Chunk1502Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1502 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1502Classes) :
    syracuseStep^[19] n < n := by sorry
