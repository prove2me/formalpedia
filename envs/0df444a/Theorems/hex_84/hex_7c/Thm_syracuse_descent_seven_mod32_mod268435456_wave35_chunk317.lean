-- Prove2me | Theorems.hex_84.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk317
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk317
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:26.934221+00:00
-- url     : https://prove2.me/theorems/847c7210-2fe9-5184-aeda-c02ae2b46c36
-- title:
--   Syracuse 15-step descent, wave 35 chunk 317 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 317 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6a.hex_53.Def_syracuseSevenMod32New30Step14Wave35Chunk317Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk317 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk317Classes) :
    syracuseStep^[15] n < n := by sorry
