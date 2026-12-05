-- Prove2me | Theorems.hex_9f.hex_db.Thm_WeilConjectures_Etale_kummer_long_exact_affine_curve
-- name    : WeilConjectures.Etale.kummer_long_exact_affine_curve
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:00.289125+00:00
-- url     : https://prove2.me/theorems/9fdbc29c-fd1b-5d8c-8c31-397e9de6f8f2
-- title:
--   Consequences of the Kummer sequence on an affine smooth curve
-- statement:
--   Let $k$ be an algebraically closed field and $X$ an integral affine scheme, smooth of relative dimension $1$ over $k$ (an affine smooth connected curve), and $n\ge 1$ with $n\neq 0$ in $k$. Then:
--
--   - if $\Gamma(X,\mathcal O)^\times/(\Gamma(X,\mathcal O)^\times)^n$ and the $n$-torsion of $\operatorname{Pic}(X)=H^1(X,\mathbb G_m)$ are finite, so is $H^1(X_{\mathrm{et}},\mu_n)$;
--   - $\operatorname{Pic}(X)/n\cong H^2(X_{\mathrm{et}},\mu_n)$;
--   - $H^q(X_{\mathrm{et}},\mu_n)=0$ for $q\ge 3$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §5, the case of an affine smooth curve (Kummer sequence, finiteness of $H^q(X,\mu_n)$, vanishing for $q>1$), p. 56 (PDF p. 72). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.kummer_long_exact_affine_curve
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    (Finite (Γ(X, ⊤)ˣ ⧸ (powMonoidHom (α := Γ(X, ⊤)ˣ) n).range) →
      Finite {x : (Gm X).H 1 // n • x = 0} →
        Finite ((mu X n).H 1)) ∧
    Nonempty (((Gm X).H 1 ⧸
        (nsmulAddMonoidHom (α := (Gm X).H 1) n).range) ≃+
      (mu X n).H 2) ∧
    ∀ m : ℕ, Subsingleton ((mu X n).H (m + 3)) := by sorry
