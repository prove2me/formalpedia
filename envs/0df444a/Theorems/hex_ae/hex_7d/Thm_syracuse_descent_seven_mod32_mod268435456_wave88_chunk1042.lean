-- Prove2me | Theorems.hex_ae.hex_7d.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1042
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1042
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:04.274707+00:00
-- url     : https://prove2.me/theorems/ae7dd2ac-114a-5e0b-ae58-672936c156de
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1042 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1042 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ec.hex_e2.Def_syracuseSevenMod32New32Step18Wave88Chunk1042Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1042 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1042Classes) :
    syracuseStep^[19] n < n := by sorry
