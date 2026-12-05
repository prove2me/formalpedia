-- Prove2me | Theorems.hex_85.hex_97.Thm_WeilConjectures_PoincareDuality_traceDuality_of_generators
-- name    : WeilConjectures.PoincareDuality.traceDuality_of_generators
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:46:12.216527+00:00
-- url     : https://prove2.me/theorems/8597a2b2-5467-538a-be42-f59f20ac1db4
-- title:
--   Duality for constructible sheaves from duality on generators
-- statement:
--   Let $U=\bar X\setminus Z$, $d\in\mathbb N$ and $\mathrm{Tr}:H^{2d}_c(U,\mathbb Q_\ell/\mathbb Z_\ell)\to\mathbb Q_\ell/\mathbb Z_\ell$. Suppose that (i) degree-zero duality holds for every generator $j_!\Lambda_\nu$ ($j:V\to U$ étale); (ii) every $\ell$-primary constructible torsion sheaf is a quotient of a constructible generator; (iii) positive-degree classes of $\operatorname{Ext}^s(-,\mathbb Q_\ell/\mathbb Z_\ell)$ and, for $r<2d$, linear forms on $H^r_c(U,-)$ are effaced by such quotients; (iv) $H^r_c(U,F)=0$ for $r>2d$. Then trace duality holds for every $\ell$-primary constructible torsion sheaf on $U$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, Lemma 1.15, p. 145. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

theorem WeilConjectures.PoincareDuality.traceDuality_of_generators (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (h0 : ∀ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) [Etale j] (ν : ℕ),
      DegZeroDuality ℓ i d Tr (shriekGen ℓ j ν))
    (hgen : ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
      ∃ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) (_ : Etale j) (ν : ℕ)
        (p : shriekGen ℓ j ν ⟶ F), IsConstructibleTorsion (shriekGen ℓ j ν) ∧ Epi p)
    (hExt : ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → ∀ s, 0 < s → ∀ y : Ext F (qSh ℓ (openCompl i).toScheme) s,
      ∃ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) (_ : Etale j) (ν : ℕ)
        (p : shriekGen ℓ j ν ⟶ F), IsConstructibleTorsion (shriekGen ℓ j ν) ∧
          Epi p ∧ (Ext.mk₀ p).comp y (zero_add s) = 0)
    (hHc : ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → ∀ r, r < 2 * d →
      ∀ α : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r →+ QlZl ℓ,
      ∃ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) (_ : Etale j) (ν : ℕ)
        (p : shriekGen ℓ j ν ⟶ F), IsConstructibleTorsion (shriekGen ℓ j ν) ∧
          Epi p ∧ α.comp (hcMap i p r) = 0)
    (hvan : ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → ∀ r, 2 * d < r → Subsingleton (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r)) :
    ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → TraceDuality ℓ i d Tr F := by sorry
