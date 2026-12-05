-- Prove2me | Theorems.hex_91.hex_89.Thm_WeilConjectures_PoincareDuality_hcMap_eq_zero_of_biproduct
-- name    : WeilConjectures.PoincareDuality.hcMap_eq_zero_of_biproduct
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:46.888929+00:00
-- url     : https://prove2.me/theorems/918902ce-ccac-53b5-915a-3d9f0291be26
-- title:
--   Compactly supported cohomology kills a map out of a finite direct sum if it kills each component
-- statement:
--   Let $b:\bigoplus_kF_k\to G$ be a morphism of abelian sheaves on $U_{\text{ét}}$, $U=\bar X\setminus Z$. If $H^r_c(U,-)$ sends each restriction $F_k\to G$ to zero, it sends $b$ to zero.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Poincaré duality in dimension d”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, Theorem 1.13 (Poincaré duality), p. 144 (PDF p. 160). J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Theorem 24.1 (Poincaré duality for a nonsingular variety over an algebraically closed field), p. 144. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen

theorem WeilConjectures.PoincareDuality.hcMap_eq_zero_of_biproduct {n : ℕ} {f : Fin n → SmallEtaleAbelianSheaf (openCompl i).toScheme}
    {Z : SmallEtaleAbelianSheaf (openCompl i).toScheme} (b : (⨁ f) ⟶ Z) (r : ℕ)
    (h : ∀ k, hcMap i (biproduct.ι f k ≫ b) r = 0) : hcMap i b r = 0 := by sorry
