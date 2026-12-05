-- Prove2me | Theorems.hex_9a.hex_40.Thm_WeilConjectures_PoincareDuality_FundSucc_higher_shriekGenMap_factor_of_loc
-- name    : WeilConjectures.PoincareDuality.FundSucc.higher_shriekGenMap_factor_of_loc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:13:12.692655+00:00
-- url     : https://prove2.me/theorems/9a408c6f-cd5d-52d2-a60f-59b10afd1a0d
-- title:
--   Maps of generator sheaves factor after étale base change
-- statement:
--   If `ShriekLocProp` holds for $\bar f$ and its base change, the map induced on higher compactly supported direct images of generator sheaves factors through the base change along $\tau$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.FundSucc
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

theorem WeilConjectures.PoincareDuality.FundSucc.higher_shriekGenMap_factor_of_loc (hL : ShriekLocProp fbar)
    (hL' : ShriekLocProp (locF fbar τ)) {W₀ U₂ W₁ T' : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀]
    (j₂ : U₂ ⟶ pullback j₀ (locπ j fbar τ)) [Etale j₂] (t : W₁ ⟶ U₂) [Etale t]
    (h'' : T' ⟶ T) [Etale h''] [IsSeparated h''] [QuasiCompact h'']
    (k : W₁ ⟶ locW (locJ j fbar τ) (locF fbar τ) h'') [Etale k]
    (hk : k ≫ locπ (locJ j fbar τ) (locF fbar τ) h'' =
      (t ≫ j₂) ≫ pullback.snd j₀ (locπ j fbar τ)) (ν q : ℕ)
    (α : (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).obj
        (shriekGen ℓ (j₂ ≫ pullback.snd j₀ (locπ j fbar τ)) ν) ⟶ shriekGen ℓ (𝟙 T) ν)
    (β : shriekGen ℓ (𝟙 T) ν ⟶ (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).obj
        (shriekGen ℓ (pullback.snd j₀ (locπ j fbar τ)) ν))
    (hαβ : α ≫ β = (RfShriek.higher (locJ j fbar τ) (locF fbar τ) q).map
        (shriekGenMap ℓ (pullback.snd j₀ (locπ j fbar τ)) j₂ ν)) :
    ∃ (A : (RfShriek.higher j fbar q).obj
          (shriekGen ℓ ((t ≫ j₂ ≫ pullback.fst j₀ (locπ j fbar τ)) ≫ j₀) ν) ⟶
        (shriek τ).obj (shriekGen ℓ (h'' ≫ 𝟙 T) ν))
      (C : (shriek τ).obj (shriekGen ℓ (𝟙 T) ν) ⟶ (RfShriek.higher j fbar q).obj
        (shriekGen ℓ j₀ ν)),
      (RfShriek.higher j fbar q).map
          (shriekGenMap ℓ j₀ (t ≫ j₂ ≫ pullback.fst j₀ (locπ j fbar τ)) ν) =
        A ≫ (shriek τ).map (shriekGenMap ℓ (𝟙 T) h'' ν) ≫ C := by sorry
