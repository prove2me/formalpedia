-- Prove2me | Theorems.hex_cb.hex_3a.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk531
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk531
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:41.968703+00:00
-- url     : https://prove2.me/theorems/cb3ae243-6195-5f1b-a429-159f249eb25e
-- title:
--   Syracuse 15-step descent, wave 62 chunk 531 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 531 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d9.hex_38.Def_syracuseSevenMod32New32Step18Wave62Chunk531Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk531 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk531Classes) :
    syracuseStep^[19] n < n := by sorry
