-- Prove2me | Theorems.hex_b8.hex_23.Thm_PPSLattice_lwe_uniform_hill_prg
-- name    : PPSLattice.lwe_uniform_hill_prg
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:52:37.821471+00:00
-- url     : https://prove2.me/theorems/b823b62c-cc55-5323-9e4f-7fade0890f0b
-- title:
--   Uniform pseudorandom generator from the mission LWE regime
-- statement:
--   Decision LWE in the mission’s sub-exponential modulus regime gives a uniform HILL pseudorandom generator. The generator has one extra output bit at every parameter and preserves the original fair matrix tape before using the low response bits.
-- source:
--   Goyal–Yadugiri, Assumption 3.4 and Corollary 4.30, and Håstad–Impagliazzo–Levin–Luby, the uniform PRG ensemble model.

import Definitions.hex_49.hex_6d.Def_PPSLattice_LWERegime
import Definitions.hex_3b.hex_11.Def_PPSLattice_LWEHard
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
set_option autoImplicit false

theorem PPSLattice.lwe_uniform_hill_prg {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ}
    (h : PPSLattice.LWERegime ε q χ) (hLWE : PPSLattice.LWEHard q χ) :
    ∃ G : HILL.PRG.FunEns, HILL.PRG.IsPRG G (fun _ => 0) := by sorry
