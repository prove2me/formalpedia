-- Prove2me | Theorems.hex_b3.hex_2f.Thm_WeilConjectures_CurveTrace_finite_H_of_finite_coefficients
-- name    : WeilConjectures.CurveTrace.finite_H_of_finite_coefficients
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:13.327043+00:00
-- url     : https://prove2.me/theorems/b32f2a0e-4bb1-5630-94f8-8ff419b42902
-- title:
--   Finite cohomology for all finite coefficients from prime coefficients
-- statement:
--   Let $E$ be an exact additive functor from abelian groups to abelian sheaves on $X_{ét}$ (universe $0$) and $n\in\mathbb N$. If $H^q(X,E(\mathbb Z/\ell))$ is finite for every prime $\ell\mid n$ and every $q$, then $H^q(X,E(M))$ is finite for every finite abelian group $M$ killed by $n$ and every $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 83.4 (tag 0A5C): the statements of Situation 83.1 pass to extensions, p. 154. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}}

theorem WeilConjectures.CurveTrace.finite_H_of_finite_coefficients (E : Ab.{1} ⥤ SmallEtaleAbelianSheaf X)
    [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (n : ℕ)
    (hprime : ∀ (ℓ : ℕ), ℓ.Prime → ℓ ∣ n → ∀ q : ℕ,
      Finite ((E.obj (TorsionColim.zmodAb.{0} ℓ)).H q)) :
    ∀ (M : Ab.{1}), Finite (ToType M) → (∀ m : ToType M, n • m = 0) →
      ∀ q : ℕ, Finite ((E.obj M).H q) := by sorry
