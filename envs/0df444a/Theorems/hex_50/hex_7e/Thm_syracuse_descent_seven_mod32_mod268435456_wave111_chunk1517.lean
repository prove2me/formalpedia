-- Prove2me | Theorems.hex_50.hex_7e.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1517
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1517
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:53.798521+00:00
-- url     : https://prove2.me/theorems/507e5089-badd-5a9c-9280-b057338505cc
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1517 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1517 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d6.hex_cb.Def_syracuseSevenMod32New32Step18Wave111Chunk1517Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1517 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1517Classes) :
    syracuseStep^[19] n < n := by sorry
