-- Prove2me | Theorems.hex_c5.hex_ea.Thm_WeilConjectures_Etale_exact_pushforward_and_isZero_higherDirectImage_of_isFinite
-- name    : WeilConjectures.Etale.exact_pushforward_and_isZero_higherDirectImage_of_isFinite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:25.012369+00:00
-- url     : https://prove2.me/theorems/c5ea7044-2afd-5b08-8f78-676334307df0
-- title:
--   Finite direct images are exact
-- statement:
--   For a finite morphism $\pi:Y\to X$, $\pi_*:\mathrm{Ab}(Y_{\mathrm{et}})\to\mathrm{Ab}(X_{\mathrm{et}})$ is exact and $R^{n+1}\pi_*G=0$ for every abelian sheaf $G$ and $n\in\mathbb N$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83–84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_c8.Def_WeilConjectures_P1Proper_N18Finite

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
universe u

theorem WeilConjectures.Etale.exact_pushforward_and_isZero_higherDirectImage_of_isFinite
    {X Y : Scheme.{u}} (π : Y ⟶ X) [IsFinite π] :
    (smallEtalePushforward π).PreservesHomology ∧
      ∀ (G : SmallEtaleAbelianSheaf Y) (n : ℕ),
        IsZero ((WeilConjectures.Etale.higherDirectImage π (n + 1)).obj G) := by sorry
