-- Prove2me | Theorems.hex_cc.hex_e7.Thm_HodgeComputer_FourPlusTwoResidual_exists_rational_affine_twisted_current
-- name    : HodgeComputer.FourPlusTwoResidual.exists_rational_affine_twisted_current
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T11:11:31.431945+00:00
-- url     : https://prove2.me/theorems/cce711de-725a-5ed0-adfa-b089e1931805
-- title:
--   Rational affine twisted current with source y^3
-- statement:
--   **Claim.** Over $K=\mathrm{Frac}(\mathbb{C}[x,y,z])$ with $\delta_i$ extending $\partial_i$, ∃ rational $q$ with
--   $$2\sum q_i\delta_i(h)-3h\sum\delta_i(q_i)=3y^3.$$
--
--   **Donors (Hexagon):** math.AC localization; math.AG de Rham/residue; cs.SC syzygy.

import Definitions.hex_c7.hex_8c.Def_HodgeComputerFourPlusTwoRationalCurrent
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
noncomputable section

theorem HodgeComputer.FourPlusTwoResidual.exists_rational_affine_twisted_current :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K)
      (_ : Algebra (MvPolynomial (Fin 3) ℂ) K)
      (_ : IsFractionRing (MvPolynomial (Fin 3) ℂ) K)
      (δ : Fin 3 → Derivation ℤ K K) (q : Fin 3 → K),
      (∀ (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ),
          δ i (algebraMap (MvPolynomial (Fin 3) ℂ) K p) =
            algebraMap (MvPolynomial (Fin 3) ℂ) K (MvPolynomial.pderiv i p)) ∧
        (2 : K) * (∑ i, q i * δ i (algebraMap (MvPolynomial (Fin 3) ℂ) K
              HodgeComputer.FourPlusTwoResidual.affineCore)) -
          (3 : K) * algebraMap (MvPolynomial (Fin 3) ℂ) K
              HodgeComputer.FourPlusTwoResidual.affineCore * (∑ i, δ i (q i)) =
          (3 : K) * algebraMap (MvPolynomial (Fin 3) ℂ) K (MvPolynomial.X 1 ^ 3) := by sorry
