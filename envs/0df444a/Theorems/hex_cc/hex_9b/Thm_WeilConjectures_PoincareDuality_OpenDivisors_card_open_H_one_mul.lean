-- Prove2me | Theorems.hex_cc.hex_9b.Thm_WeilConjectures_PoincareDuality_OpenDivisors_card_open_H_one_mul
-- name    : WeilConjectures.PoincareDuality.OpenDivisors.card_open_H_one_mul
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T17:54:30.679202+00:00
-- url     : https://prove2.me/theorems/cc9b3b41-6862-57c2-adcd-915012c58db2
-- title:
--   Order of the first cohomology group of an open curve
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. $|H^1(U,\Lambda_\nu)|\cdot\ell^{\nu+1}=|H^1(X,\Lambda_\nu)|\cdot(\ell^{\nu+1})^{|Z(K)|}$ when $U$ and $Z$ are nonempty.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5b.hex_91.Def_WeilConjectures_PoincareDuality_CurveDualityBoundaryCard

open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
  [Nonempty (openCompl i).toScheme] [Nonempty Z]
local notation "B" => BoundaryPoints (i ≫ c)
variable [CompactSpace X] [IsIntegral (openCompl i).toScheme] [CompactSpace (openCompl i).toScheme]
  [SmoothOfRelativeDimension 1 ((jCompl i) ≫ c)]
include c

theorem WeilConjectures.PoincareDuality.OpenDivisors.card_open_H_one_mul (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Nat.card (Hfin ℓ (openCompl i).toScheme ν 1) * (ℓ ^ (ν + 1)) =
      Nat.card (Hfin ℓ X ν 1) * (ℓ ^ (ν + 1)) ^ Nat.card B := by sorry
