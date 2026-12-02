-- Prove2me | Theorems.hex_a1.hex_ec.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1234
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1234
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:30.807395+00:00
-- url     : https://prove2.me/theorems/a1ec1c92-f138-5efc-bb61-881afed1df5c
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1234 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1234 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_7b.Def_syracuseSevenMod32New32Step18Wave97Chunk1234Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1234 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1234Classes) :
    syracuseStep^[19] n < n := by sorry
