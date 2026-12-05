-- Prove2me | Theorems.hex_c7.hex_62.Thm_WeilConjectures_PoincareDuality_card_compactH1_lam_dual_of_boundary
-- name    : WeilConjectures.PoincareDuality.card_compactH1_lam_dual_of_boundary
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:13.816199+00:00
-- url     : https://prove2.me/theorems/c7625448-2ab2-51c0-8082-64e307303a9f
-- title:
--   Size of the dual of H¹ with compact support, nonempty boundary
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. When $U$ and $Z$ are nonempty, the number of homomorphisms $H^1(X,j_!\Lambda_\nu)\to\mathbb Q_\ell/\mathbb Z_\ell$ is at most $|\mathrm{Ext}^1_U(\Lambda_\nu,\mathbb Q_\ell/\mathbb Z_\ell)|$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.card_compactH1_lam_dual_of_boundary
    {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
    [Nonempty (openCompl i).toScheme] [Nonempty Z]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Nat.card (SmallEtaleCohomology X ((shriek (jCompl i)).obj
      (const (openCompl i).toScheme (Lam.{0} ℓ ν))) 1 →+ QlZl ℓ) ≤
      Nat.card (Ext (const (openCompl i).toScheme (Lam.{0} ℓ ν))
        (qSh ℓ (openCompl i).toScheme) 1) := by sorry
