-- Prove2me | Theorems.hex_89.hex_8b.Thm_HodgeComputer_FourPlusTwoResidual_exists_denominator_free_fixed_support_numerators
-- name    : HodgeComputer.FourPlusTwoResidual.exists_denominator_free_fixed_support_numerators
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T10:44:37.584051+00:00
-- url     : https://prove2.me/theorems/898b9dd9-648c-5dbb-8af6-4548c0b99891
-- title:
--   Denominator-free fixed-support numerators for affineCore
-- statement:
--   **Claim (L9 core).** ∃ polynomial numerators $N$ with
--   $$2\sum N_i\partial_i h-3h\sum\partial_i N_i=3y^3.$$
--
--   **Donors (Hexagon):** math.AC Macaulay/resultant; cs.SC syzygy; math.AG swept support. Via proved `fixedSupport_of_denominator_free_system`, this yields `FixedSupportEquation B 0 N` for every $B\neq0$.

import Definitions.hex_c7.hex_8c.Def_HodgeComputerFourPlusTwoRationalCurrent

set_option autoImplicit false
noncomputable section

theorem HodgeComputer.FourPlusTwoResidual.exists_denominator_free_fixed_support_numerators :
    ∃ (N : Fin 3 → MvPolynomial (Fin 3) ℂ),
      2 * (∑ i, N i * MvPolynomial.pderiv i HodgeComputer.FourPlusTwoResidual.affineCore) -
          3 * HodgeComputer.FourPlusTwoResidual.affineCore * (∑ i, MvPolynomial.pderiv i (N i)) =
        3 * MvPolynomial.X 1 ^ 3 := by sorry
