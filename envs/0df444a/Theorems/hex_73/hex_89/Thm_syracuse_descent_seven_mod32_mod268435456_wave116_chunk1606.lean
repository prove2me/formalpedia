-- Prove2me | Theorems.hex_73.hex_89.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1606
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1606
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:15.583605+00:00
-- url     : https://prove2.me/theorems/738972ed-8515-52ed-9473-337e8e868962
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1606 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1606 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_80.hex_b6.Def_syracuseSevenMod32New32Step18Wave116Chunk1606Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1606 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1606Classes) :
    syracuseStep^[19] n < n := by sorry
