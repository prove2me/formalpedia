-- Prove2me | Theorems.hex_7f.hex_3b.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk445
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk445
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:37.934159+00:00
-- url     : https://prove2.me/theorems/7f3b5e8c-400b-5b85-b648-f24c20cc6d36
-- title:
--   Syracuse 15-step descent, wave 58 chunk 445 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 445 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_03.hex_80.Def_syracuseSevenMod32New32Step18Wave58Chunk445Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk445 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk445Classes) :
    syracuseStep^[19] n < n := by sorry
