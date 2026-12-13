-- Prove2me | Theorems.hex_d6.hex_f6.Thm_ElliottHalberstam_exists_norm_LFunction_one_le
-- name    : ElliottHalberstam.exists_norm_LFunction_one_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:04:48.383764+00:00
-- url     : https://prove2.me/theorems/d6f6ea46-cc16-5fe3-9cdb-0a816f68fefc
-- title:
--   An upper bound for L(1, χ)
-- statement:
--   There is $C \ge 1$ such that for every $q \ge 1$ and every non-principal Dirichlet character $\chi$ modulo $q$,
--   $$|L(1, \chi)| \le C\,(1 + \log q)^2.$$
--
--   _Role:_ the upper bound for the other $L(1,\cdot)$ factors in the four-fold inequality.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelRealZeros.lean#L138-L170

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LFunction_one_le :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖LFunction χ 1‖ ≤ C * (1 + Real.log q) ^ 2 := by sorry
