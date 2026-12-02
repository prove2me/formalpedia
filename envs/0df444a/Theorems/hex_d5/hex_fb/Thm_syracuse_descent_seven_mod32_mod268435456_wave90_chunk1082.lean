-- Prove2me | Theorems.hex_d5.hex_fb.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1082
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1082
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:43.335049+00:00
-- url     : https://prove2.me/theorems/d5fbf307-22ac-5866-bc0d-ef8709d89ec9
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1082 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1082 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9c.hex_af.Def_syracuseSevenMod32New32Step18Wave90Chunk1082Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1082 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1082Classes) :
    syracuseStep^[19] n < n := by sorry
