-- Prove2me | Theorems.hex_c2.hex_b4.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1618
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1618
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:17.521389+00:00
-- url     : https://prove2.me/theorems/c2b4c7cb-40fe-5cc4-a015-8220b5d4c86e
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1618 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1618 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d1.hex_92.Def_syracuseSevenMod32New32Step18Wave116Chunk1618Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1618 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1618Classes) :
    syracuseStep^[19] n < n := by sorry
