-- Prove2me | Theorems.hex_a7.hex_37.Thm_WeilConjectures_Etale_TraceFlat_pullback_comp_id_comparison
-- name    : WeilConjectures.Etale.TraceFlat.pullback_comp_id_comparison
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:25:45.117684+00:00
-- url     : https://prove2.me/theorems/a73733d0-4f8e-59d0-9fef-60d51f619900
-- title:
--   Comparison of iterated pullbacks along an identity
-- statement:
--   Canonical maps between $W\times_YX$, $W\times_Y(X\xrightarrow{\mathrm{id}}X\to Y)$ and $(W\times_YX)\times_XX$ that commute with the projections are compatible: the composite of two of them is the third.
-- source:
--   Auxiliary lemma of this formalization (fibre products, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.TraceFlat.pullback_comp_id_comparison {X Y W : Scheme.{0}} (f : X ⟶ Y) (v : W ⟶ Y)
    (a : pullback v f ⟶ pullback v (𝟙 X ≫ f))
    (b : pullback v (𝟙 X ≫ f) ⟶ pullback (pullback.snd v f) (𝟙 X))
    (c : pullback v f ⟶ pullback (pullback.snd v f) (𝟙 X))
    (ha₁ : a ≫ pullback.fst v (𝟙 X ≫ f) = pullback.fst v f)
    (ha₂ : a ≫ pullback.snd v (𝟙 X ≫ f) = pullback.snd v f)
    (hb₁ : b ≫ pullback.fst (pullback.snd v f) (𝟙 X) ≫ pullback.fst v f =
      pullback.fst v (𝟙 X ≫ f))
    (hb₂ : b ≫ pullback.snd (pullback.snd v f) (𝟙 X) = pullback.snd v (𝟙 X ≫ f))
    (hc₁ : c ≫ pullback.fst (pullback.snd v f) (𝟙 X) = 𝟙 (pullback v f))
    (hc₂ : c ≫ pullback.snd (pullback.snd v f) (𝟙 X) = pullback.snd v f) :
    a ≫ b = c := by sorry
