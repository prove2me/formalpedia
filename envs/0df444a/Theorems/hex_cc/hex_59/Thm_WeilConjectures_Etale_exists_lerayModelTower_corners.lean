-- Prove2me | Theorems.hex_cc.hex_59.Thm_WeilConjectures_Etale_exists_lerayModelTower_corners
-- name    : WeilConjectures.Etale.exists_lerayModelTower_corners
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:13:56.002323+00:00
-- url     : https://prove2.me/theorems/cc59b9be-b5d3-5916-bd94-a9bb44caa215
-- title:
--   The corners of a model tower
-- statement:
--   For a model tower $T_w$ of $f_1:X\to Y_1$, $f_2:Y_1\to Y_2$ (with $i_3$ an open immersion and $r_3$ of finite type over $K$), there exist schemes $A_1,A_2,A_{12}$, open immersions $v_1,v_2,v_{12},t_2,t_{12},\tau$ and proper locally projective $s_1,s_2,s_{12},\pi$ such that the five squares $t_2/s_2$ over $b_2/i_3$, $t_{12}/\pi$ over $G_1.b/t_2$, $\tau/s_1$ over $\pi/v_2$, $t_{12}/s_{12}$ over $G_1.b\,b_2/i_3$ and $\tau t_{12}/s_1$ over $G_1.b/u_2$ are cartesian, $v_1s_1=f_1$, $v_2s_2=f_2$, $v_{12}s_{12}=f_2f_1$, $s_{12}=s_2\pi$, $t_2v_2=u_2$, $t_{12}\tau v_1=G_1.u$ and $\tau v_1=v_{12}$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6 (iii) and 5.1.8 (i), pp. 215–219, and 3.3.2, p. 195. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_c5.Def_WeilConjectures_Etale_LerayModelTower_RecOn

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

theorem WeilConjectures.Etale.exists_lerayModelTower_corners {K : Type} [Field K] {X Y₁ Y₂ S P M₃ : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) (p : P ⟶ S) (i₃ : Y₂ ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ S)
    [LocallyOfFiniteType (r₃ ≫ w)] (f₁ : X ⟶ Y₁) (f₂ : Y₁ ⟶ Y₂)
    (Tw : LerayModelTower w j p i₃ r₃ f₁ f₂) :
    ∃ (A₁ A₂ A₁₂ : Scheme.{0}) (v₁ : X ⟶ A₁) (s₁ : A₁ ⟶ Y₁) (v₂ : Y₁ ⟶ A₂) (s₂ : A₂ ⟶ Y₂)
      (v₁₂ : X ⟶ A₁₂) (s₁₂ : A₁₂ ⟶ Y₂) (t₂ : A₂ ⟶ Tw.T₂) (t₁₂ : A₁₂ ⟶ Tw.G₁.T) (τ : A₁ ⟶ A₁₂)
      (π : A₁₂ ⟶ A₂),
      IsOpenImmersion v₁ ∧ IsProper s₁ ∧ IsOpenImmersion v₂ ∧ IsProper s₂ ∧ IsOpenImmersion v₁₂ ∧
      IsProper s₁₂ ∧ LocallyProjective K s₁ ∧ LocallyProjective K s₂ ∧ LocallyProjective K s₁₂ ∧
      IsOpenImmersion t₂ ∧ IsOpenImmersion t₁₂ ∧ IsOpenImmersion τ ∧ IsProper π ∧ LocallyProjective K π ∧
      IsPullback t₂ s₂ Tw.b₂ i₃ ∧ IsPullback t₁₂ π Tw.G₁.b t₂ ∧ IsPullback τ s₁ π v₂ ∧
      IsPullback t₁₂ s₁₂ (Tw.G₁.b ≫ Tw.b₂) i₃ ∧ IsPullback (τ ≫ t₁₂) s₁ Tw.G₁.b Tw.u₂ ∧
      v₁ ≫ s₁ = f₁ ∧ v₂ ≫ s₂ = f₂ ∧ v₁₂ ≫ s₁₂ = f₁ ≫ f₂ ∧ π ≫ s₂ = s₁₂ ∧ v₂ ≫ t₂ = Tw.u₂ ∧
      v₁ ≫ τ ≫ t₁₂ = Tw.G₁.u ∧ v₁ ≫ τ = v₁₂ := by sorry
