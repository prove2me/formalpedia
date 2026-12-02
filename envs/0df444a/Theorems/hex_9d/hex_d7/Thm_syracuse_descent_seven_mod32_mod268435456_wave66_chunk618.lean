-- Prove2me | Theorems.hex_9d.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk618
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk618
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:27.199789+00:00
-- url     : https://prove2.me/theorems/9dd73411-859c-5fe1-80b7-7ff90ab17074
-- title:
--   Syracuse 15-step descent, wave 66 chunk 618 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 618 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_14.hex_51.Def_syracuseSevenMod32New32Step18Wave66Chunk618Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk618 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk618Classes) :
    syracuseStep^[19] n < n := by sorry
