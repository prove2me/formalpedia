-- Prove2me | Theorems.hex_cd.hex_0c.Thm_QStab_Sec9_Cells_boundedLiftBand
-- name    : QStab.Sec9.Cells.boundedLiftBand
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-17T01:16:20.547102+00:00
-- url     : https://prove2.me/theorems/cd0cb389-0cff-505a-8052-5f45c90fbaf2
-- title:
--   Boolean to bounded lift on the regime-3 band [13/25, R_old]
-- statement:
--   If the deficit is non-negative for every balanced Boolean f on the band 13/25 <= |rho| <= R_old, then it is non-negative for every balanced bounded f on the same band.  This is the lift that turns the Boolean regime-3 statement into the platform bounded regime-3 statement SymQStab.Half.regime3.  Port of the accepted card source SymQStab_Half_boundedLift.lean (round-61) with the |rho| <= 1 window replaced by the regime-3 window.
-- source:
--   google-research/symmetric-q-stability-lean @ d891d0d792fccc54fb9d4cd7a61ac6756678141d (Apache-2.0); Javanmard-Mirrokni-Woodruff, arXiv:2612.11578, Section 9.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

theorem QStab.Sec9.Cells.boundedLiftBand :
(∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      SymQStab.Spec.IsBalanced f → SymQStab.Spec.IsBoolean f → 13 / 25 ≤ |ρ| → |ρ| ≤ SymQStab.Structure.R_old → 0 ≤ SymQStab.Spec.deficit ρ f) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      SymQStab.Spec.IsBalanced f → SymQStab.Spec.IsBounded f → 13 / 25 ≤ |ρ| → |ρ| ≤ SymQStab.Structure.R_old → 0 ≤ SymQStab.Spec.deficit ρ f) := by
  sorry
