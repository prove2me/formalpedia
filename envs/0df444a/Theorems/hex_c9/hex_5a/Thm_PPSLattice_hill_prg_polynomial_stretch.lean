-- Prove2me | Theorems.hex_c9.hex_5a.Thm_PPSLattice_hill_prg_polynomial_stretch
-- name    : PPSLattice.hill_prg_polynomial_stretch
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:15:25.510371+00:00
-- url     : https://prove2.me/theorems/c95a4d98-6051-5764-8614-7801e52b18b0
-- title:
--   Uniform polynomial stretch amplification for HILL ensembles
-- statement:
--   A uniform HILL pseudorandom generator with any positive stretch gives a uniform generator with any publicly computable polynomial stretch at the same seed length and security parameter. The result holds in the exact bit-string and adversary model of the HILL formalization.
-- source:
--   Håstad, Impagliazzo, Levin, Luby, A Pseudorandom Generator from Any One-Way Function, https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf. Iterative polynomial stretch with a finite uniform hybrid index.

import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
set_option autoImplicit false

theorem PPSLattice.hill_prg_polynomial_stretch (G : HILL.PRG.FunEns) (hG : HILL.PRG.IsPRG G (fun _ => 0))
    (calls : ℕ → ℕ) (hc : HILL.PRG.PTimeParam calls)
    (hp : ∀ n, 1 ≤ n → 0 < calls n) :
    ∃ H : HILL.PRG.FunEns, H.t = G.t ∧ H.ℓ = (fun n => G.t n+calls n) ∧
      HILL.PRG.IsPRG H (fun _ => 0) := by sorry
