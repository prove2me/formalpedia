-- Prove2me | Theorems.hex_74.hex_d6.Thm_WeilConjectures_Etale_exists_stage_etale_nbhd
-- name    : WeilConjectures.Etale.exists_stage_etale_nbhd
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:24.931599+00:00
-- url     : https://prove2.me/theorems/74d6f98d-d493-591a-a262-e76574ae3a80
-- title:
--   An étale neighbourhood over a limit descends to a stage
-- statement:
--   Let $T$, $X$ be affine, $(D_i)$ a cofiltered diagram of affine schemes over $T$ with limit $D=\lim_iD_i$, $f:X\to T$, $j_2:U_2\to X\times_TD$ étale and $u_2\in U_2$. Then there are a stage $l$, an affine $V$ and an étale $g:V\to X\times_TD_l$, and a map $h:V\times_{X\times_TD_l}(X\times_TD)\to U_2$ over $X\times_TD$ whose image contains $u_2$.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 8.10 (tag 07RP), p. 21. Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 4.11 (tag 01Z4), p. 6. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.exists_stage_etale_nbhd {I : Type} [SmallCategory I] [IsCofiltered I] {T X : Scheme.{0}}
    [IsAffine T] [IsAffine X] (Dg : I ⥤ Scheme.{0}) [∀ i, IsAffine (Dg.obj i)]
    (t : ∀ i, Dg.obj i ⟶ T) (ht : ∀ {i j : I} (a : i ⟶ j), Dg.map a ≫ t j = t i) {c : Cone Dg}
    (hc : IsLimit c) (tc : c.pt ⟶ T) (htc : ∀ i, c.π.app i ≫ t i = tc) (f : X ⟶ T)
    {U₂ : Scheme.{0}} (j₂ : U₂ ⟶ pullback f tc) [AlgebraicGeometry.Etale j₂] (u₂ : U₂) :
    ∃ (l : I) (V : Scheme.{0}) (_ : IsAffine V) (g : V ⟶ pullback f (t l))
      (_ : AlgebraicGeometry.Etale g)
      (h : pullback g (pullback.lift (pullback.fst f tc) (pullback.snd f tc ≫ c.π.app l)
        (by rw [Category.assoc, htc, pullback.condition])) ⟶ U₂),
      h ≫ j₂ = pullback.snd _ _ ∧ u₂ ∈ Set.range h := by sorry
