-- Prove2me | Theorems.hex_78.hex_41.Thm_WeilConjectures_PoincareDuality_hc_effaceable
-- name    : WeilConjectures.PoincareDuality.hc_effaceable
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:50.467679+00:00
-- url     : https://prove2.me/theorems/78416bea-6ef7-5dba-93c4-72885102e7a2
-- title:
--   Linear forms on compactly supported cohomology below the top degree are effaceable
-- statement:
--   With $U=\bar X\setminus Z$ noetherian, smooth of dimension $d$ and the fundamental lemma, let $F$ be an $\ell$-primary constructible torsion sheaf on $U$, $r<2d$ and $\alpha$ a linear form on $H^r_c(U,F)$. There is an epimorphism $p:j_!\Lambda_\nu\to F$ from a constructible generator ($j:V\to U$ étale) with $\alpha\circ H^r_c(p)=0$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, p. 145 (from Lemma 1.14). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_9c.Def_WeilConjectures_PoincareDuality_RelDuality

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen
variable {K : Type} [Field K] [IsAlgClosed K] (g : Xb ⟶ Spec (.of K)) [IsProper g]
include g

theorem WeilConjectures.PoincareDuality.hc_effaceable [AlgebraicGeometry.IsNoetherian (openCompl i).toScheme] (hℓ : (ℓ : K) ≠ 0)
    (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ) [SmoothOfRelativeDimension d (jCompl i ≫ g)]
    (hfund : FundamentalLemma ℓ d)
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : r < 2 * d)
    (α : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r →+ QlZl ℓ) :
    ∃ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) (_ : Etale j) (ν : ℕ)
      (p : shriekGen ℓ j ν ⟶ F), IsConstructibleTorsion (shriekGen ℓ j ν) ∧
        Epi p ∧ α.comp (hcMap i p r) = 0 := by sorry
