-- Prove2me | Theorems.hex_cc.hex_6e.Thm_ElliottHalberstam_LFunction_ofReal_im
-- name    : ElliottHalberstam.LFunction_ofReal_im
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:03:18.874124+00:00
-- url     : https://prove2.me/theorems/cc6e4f92-a76e-5e4a-bb69-b7b11656ffe7
-- title:
--   Real characters have real L-values on the real axis
-- statement:
--   Let $\chi$ is a non-principal real Dirichlet character modulo $q$ (that is, $\chi \ne 1$ and $\chi^2 = 1$). For real $\sigma > 0$,
--   $$\operatorname{Im} L(\sigma, \chi) = 0.$$
--
--   _Role:_ lets sign arguments be made for $L(\sigma,\chi)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelRealZeros.lean#L31-L53

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.LFunction_ofReal_im {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {σ : ℝ} (hσ : 0 < σ) : (LFunction χ σ).im = 0 := by sorry
