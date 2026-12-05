-- Prove2me | Theorems.hex_6e.hex_4b.Thm_AlgebraicGeometry_topTrace_pullback_finiteFlat
-- name    : AlgebraicGeometry.topTrace_pullback_finiteFlat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T12:57:51.576917+00:00
-- url     : https://prove2.me/theorems/6e4bc1aa-5953-5d0e-b5fc-608085c888c2
-- title:
--   Top trace after finite flat pullback
-- statement:
--   Let $\ell$ be a prime, $K$ an algebraically closed field in which $\ell$ is invertible, and $g:X\to\operatorname{Spec}K$ a proper morphism, smooth of relative dimension $n$ and locally projective, with $X$ irreducible. Write $Q=\mathbb Q_\ell/\mathbb Z_\ell$ and $Q_X$ for the constant sheaf on the small étale site of $X$. Then there is an isomorphism $\operatorname{Tr}:H^{2n}(X,Q_X)\cong Q$ such that, for every finite flat endomorphism $\pi:X\to X$ over $\operatorname{Spec}K$ whose fibres all have rank $\delta$, one has $\operatorname{Tr}(\pi^*z)=\delta\operatorname{Tr}(z)$ for every $z\in H^{2n}(X,Q_X)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9, conditions (Var 3) and (Var 4 (I)), pp. 358–360; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality
open scoped AlgebraicGeometry

theorem AlgebraicGeometry.topTrace_pullback_finiteFlat (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) (n : ℕ) [IsProper g] [SmoothOfRelativeDimension n g]
    [IrreducibleSpace X] (hℓ : (ℓ : K) ≠ 0) (hproj : TraceFormula.Additivity.LocallyProjective K g) :
    ∃ Tr : SmallEtaleCohomology X (qSh ℓ X) (2 * n) ≃+ QlZl ℓ,
      ∀ (π : X ⟶ X) (_ : π ≫ g = g) (δ : ℕ),
        IsFinite π → Flat π → (∀ x : X, π.finrank x = δ) →
          ∀ z, Tr (pullbackH π (qAb ℓ) (2 * n) z) = δ • Tr z := by sorry
