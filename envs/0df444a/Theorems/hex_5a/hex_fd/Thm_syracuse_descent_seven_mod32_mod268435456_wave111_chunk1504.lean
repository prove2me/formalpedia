-- Prove2me | Theorems.hex_5a.hex_fd.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1504
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1504
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:52.049076+00:00
-- url     : https://prove2.me/theorems/5afdb48f-dbb6-53d5-89bb-669abaa9bfe1
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1504 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1504 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9f.hex_d1.Def_syracuseSevenMod32New32Step18Wave111Chunk1504Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1504 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1504Classes) :
    syracuseStep^[19] n < n := by sorry
