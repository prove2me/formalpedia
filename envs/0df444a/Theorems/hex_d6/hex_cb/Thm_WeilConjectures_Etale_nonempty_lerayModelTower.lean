-- Prove2me | Theorems.hex_d6.hex_cb.Thm_WeilConjectures_Etale_nonempty_lerayModelTower
-- name    : WeilConjectures.Etale.nonempty_lerayModelTower
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:14:10.350368+00:00
-- url     : https://prove2.me/theorems/d6cbc36e-a449-574f-b3d8-7bb43c156521
-- title:
--   Existence of a model tower for a composite of three maps
-- statement:
--   Let $K$ be a field, $(j,p)$ a model of $X\to S$, $i_3:Y_2\to M_3$ and $r_3$ proper with $r_3$ locally projective, $(j_{23},p_{23})$ a model of $Y_1\to S$ with $p_{23}$ locally projective, $f_1:X\to Y_1$, $f_2:Y_1\to Y_2$ with $p_{23}j_{23}=r_3i_3f_2$ and $pj=r_3i_3f_2f_1$ ($X$, $Y_1$ Noetherian, everything of finite type over $K$). Then a model tower `LerayModelTower w j p i₃ r₃ f₁ f₂` exists (closures of graphs giving compatible proper locally projective compactifications of $f_1$, $f_2$ and $f_2f_1$).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Proposition 3.2.6, p. 193; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6 (iii) and 5.1.8 (i), pp. 215–219, and 3.3.2, p. 195. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_c5.Def_WeilConjectures_Etale_LerayModelTower_RecOn

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

theorem WeilConjectures.Etale.nonempty_lerayModelTower {K : Type} [Field K] {X Y₁ Y₂ S P M₃ P₂₃ : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (i₃ : Y₂ ⟶ M₃) (r₃ : M₃ ⟶ S) [IsProper r₃] (j₂₃ : Y₁ ⟶ P₂₃) [IsOpenImmersion j₂₃]
    (p₂₃ : P₂₃ ⟶ S) [IsProper p₂₃] (f₁ : X ⟶ Y₁) (f₂ : Y₁ ⟶ Y₂)
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (r₃ ≫ w)] [LocallyOfFiniteType (p₂₃ ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y₁]
    (hp : LocallyProjective K p) (hr₃ : LocallyProjective K r₃) (hp₂₃ : LocallyProjective K p₂₃)
    (h₂₃ : j₂₃ ≫ p₂₃ = (f₂ ≫ i₃) ≫ r₃) (h : j ≫ p = ((f₁ ≫ f₂) ≫ i₃) ≫ r₃) :
    Nonempty (LerayModelTower w j p i₃ r₃ f₁ f₂) := by sorry
