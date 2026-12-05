-- Prove2me | Theorems.hex_7f.hex_61.Thm_WeilConjectures_Etale_ProLim_pair_compat_stage
-- name    : WeilConjectures.Etale.ProLim.pair_compat_stage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:33.948373+00:00
-- url     : https://prove2.me/theorems/7f615a2f-7961-561c-8f0e-592b0372a358
-- title:
--   Compatible stage maps factor through the fibre product of descended stages
-- statement:
--   In the limit setting, with descended morphisms $d_\alpha$, $d_\beta$ to $V$ and a common stage: two maps $z_1,z_2$ from an étale $Y$-object $Z$ to the transported stages of $V_\alpha$ and $V_\beta$ which agree after the descended maps to $V$ factor through the stage of their fibre product `pairW`, compatibly with the projections and transition maps.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bd.hex_79.Def_WeilConjectures_Etale_ProLimitGlue

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ProLim
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)}
variable {i : I} {V : (E.obj i).left.Etale} {kα kβ : I} {aα : kα ⟶ i} {aβ : kβ ⟶ i}
  {Vα : (E.obj kα).left.Etale} {Vβ : (E.obj kβ).left.Etale}
  (dα : DescHom aα Vα V) (dβ : DescHom aβ Vβ V) (l₁ : Over i)
  (bα : l₁.left ⟶ kα) (hα : bα ≫ aα = l₁.hom) (bβ : l₁.left ⟶ kβ) (hβ : bβ ≫ aβ = l₁.hom)
variable (r : Over l₁.left) (f : r ⟶ Over.mk (𝟙 l₁.left)) {l₂ : Over i} (v : l₂ ⟶ l₁)
  (cr : l₂.left ⟶ r.left) (hcr : cr ≫ r.hom = v.left)
include hcr

theorem WeilConjectures.Etale.ProLim.pair_compat_stage {Z : Y.Etale}
    (z₁ : Z ⟶ stageObj kα Vα (Over.mk (v.left ≫ bα)))
    (z₂ : Z ⟶ stageObj kβ Vβ (Over.mk (v.left ≫ bβ)))
    (hz : z₁ ≫ descStageAt dα l₂ (v.left ≫ bα) (at_cond_trans v bα hα) =
      z₂ ≫ descStageAt dβ l₂ (v.left ≫ bβ) (at_cond_trans v bβ hβ)) :
    ∃ ζ : Z ⟶ stageObj l₁.left (pairW dα dβ l₁ bα hα bβ hβ) r,
      ζ ≫ stageHom _ _ f ≫ pairDα dα dβ l₁ bα hα bβ hβ = z₁ ≫ transα l₁ bα v ∧
      ζ ≫ stageHom _ _ f ≫ pairDβ dα dβ l₁ bα hα bβ hβ = z₂ ≫ transβ l₁ bβ v := by sorry
