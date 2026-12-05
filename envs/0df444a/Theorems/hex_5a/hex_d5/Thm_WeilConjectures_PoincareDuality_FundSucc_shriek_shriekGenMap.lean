-- Prove2me | Theorems.hex_5a.hex_d5.Thm_WeilConjectures_PoincareDuality_FundSucc_shriek_shriekGenMap
-- name    : WeilConjectures.PoincareDuality.FundSucc.shriek_shriekGenMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:12.72842+00:00
-- url     : https://prove2.me/theorems/5ad51aa3-5f11-520a-a6e2-e40ec4a7b9f9
-- title:
--   Extension by zero of a map of generator sheaves
-- statement:
--   For étale $g:T\to X$ and $h:T'\to T$, $g_!$ of the map of generator sheaves along $h$ is the map of generator sheaves along $h$ followed by $g$, through the composite identifications.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

theorem WeilConjectures.PoincareDuality.FundSucc.shriek_shriekGenMap {X T T' : Scheme.{0}} (g : T ⟶ X) [AlgebraicGeometry.Etale g]
    (h : T' ⟶ T) [AlgebraicGeometry.Etale h] (ν : ℕ) :
    ∃ (I : (shriek g).obj (shriekGen ℓ (h ≫ 𝟙 T) ν) ⟶ shriekGen ℓ (h ≫ g) ν)
      (J : shriekGen ℓ g ν ⟶ (shriek g).obj (shriekGen ℓ (𝟙 T) ν)),
      (shriek g).map (shriekGenMap ℓ (𝟙 T) h ν) = I ≫ shriekGenMap ℓ g h ν ≫ J := by sorry
