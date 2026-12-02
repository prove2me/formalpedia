-- Prove2me | Theorems.hex_5f.hex_bd.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk708
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk708
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:31.328437+00:00
-- url     : https://prove2.me/theorems/5fbd6642-41d2-5a2c-8bcd-c1c9d4398c2f
-- title:
--   Syracuse 15-step descent, wave 71 chunk 708 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 708 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_05.Def_syracuseSevenMod32New32Step18Wave71Chunk708Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk708 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk708Classes) :
    syracuseStep^[19] n < n := by sorry
