-- Prove2me | Theorems.hex_97.hex_ca.Thm_Gadjev2026Hardy_thm_limsup
-- name    : Gadjev2026Hardy.thm_limsup
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:56.835077+00:00
-- url     : https://prove2.me/theorems/97ca57fe-149a-5e51-81b1-520f337e2f43
-- title:
--   Theorem 1.2(iii): limsup (q^p - d_n) ln^2 n <= p pi^2 q^(p+1)
-- statement:
--   For p > 2 and every eps > 0, eventually in n, (q^p - d_n(p)) ln^2 n <= p q^(p+1) pi^2 + eps.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Theorem 1.2(iii)

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem thm_limsup {p : ℝ} (hp : 2 < p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (conjExp p ^ p - dConst p n) * Real.log n ^ 2 ≤ p * conjExp p ^ (p + 1) * π ^ 2 + ε := by
  sorry

end Gadjev2026Hardy
