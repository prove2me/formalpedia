-- Prove2me | Theorems.hex_8d.hex_43.Thm_WeilConjectures_Etale_ProLim_isPullback_descStageAt
-- name    : WeilConjectures.Etale.ProLim.isPullback_descStageAt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T15:00:05.025148+00:00
-- url     : https://prove2.me/theorems/8d43aaae-13e0-5e2c-b281-dcdfbfd0895a
-- title:
--   Transition squares between stage maps of descended morphisms are cartesian
-- statement:
--   In the setting of a cofiltered limit of étale schemes over $Y$ (`ProEtaleLimitKanExtension`), for a descended morphism $d$ and stages related by $g$, the square formed by the stage maps `descStageAt d` and the transition maps of the stages along $g$ is cartesian.
-- source:
--   Auxiliary lemma of this formalization (pro-étale limits, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_1f.hex_3e.Def_WeilConjectures_Etale_ProEtaleLimitMorphisms
import Definitions.hex_46.hex_c1.Def_WeilConjectures_Etale_ProLimitStageMaps
import Definitions.hex_04.hex_30.Def_WeilConjectures_Etale_PullbackLimit

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ProLim
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
variable {k j : I} {a : k ⟶ j} {V' : (E.obj k).left.Etale} {V : (E.obj j).left.Etale}
  (d : DescHom a V' V)
variable (l' : Over j) (b' : l'.left ⟶ k) (h : b' ≫ a = l'.hom)
variable {l'₁ l'₂ : Over j} (g : l'₁ ⟶ l'₂) (b'₂ : l'₂.left ⟶ k) (h₂ : b'₂ ≫ a = l'₂.hom)
include h₂

theorem WeilConjectures.Etale.ProLim.isPullback_descStageAt :
    IsPullback ((stageD k V').map (Over.homMk g.left rfl : Over.mk (g.left ≫ b'₂) ⟶ Over.mk b'₂))
      (descStageAt d l'₁ (g.left ≫ b'₂) (at_cond_trans g b'₂ h₂)).left
      (descStageAt d l'₂ b'₂ h₂).left ((stageD j V).map g) := by sorry
