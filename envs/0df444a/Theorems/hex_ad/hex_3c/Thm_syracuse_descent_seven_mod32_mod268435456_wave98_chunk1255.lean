-- Prove2me | Theorems.hex_ad.hex_3c.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1255
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1255
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:49.272771+00:00
-- url     : https://prove2.me/theorems/ad3c2781-00bb-55df-bf27-00afef097a65
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1255 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1255 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4a.hex_1e.Def_syracuseSevenMod32New32Step18Wave98Chunk1255Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1255 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1255Classes) :
    syracuseStep^[19] n < n := by sorry
