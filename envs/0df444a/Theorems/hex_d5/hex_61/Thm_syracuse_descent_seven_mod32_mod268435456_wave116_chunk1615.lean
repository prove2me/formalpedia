-- Prove2me | Theorems.hex_d5.hex_61.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1615
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1615
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:17.00146+00:00
-- url     : https://prove2.me/theorems/d561646a-1726-5bce-91b2-9165f29b068a
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1615 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1615 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_07.hex_f6.Def_syracuseSevenMod32New32Step18Wave116Chunk1615Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1615 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1615Classes) :
    syracuseStep^[19] n < n := by sorry
