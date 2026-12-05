-- Prove2me | Theorems.hex_92.hex_21.Thm_WeilConjectures_TraceFormula_Proj_bijective_res_of_bc
-- name    : WeilConjectures.TraceFormula.Proj.bijective_res_of_bc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:43:47.059486+00:00
-- url     : https://prove2.me/theorems/92214bbe-279a-5bff-aca6-406be782c472
-- title:
--   Restriction is bijective when base change holds
-- statement:
--   Let $T$ be terminal, $I$ and $J$ bounded-below complexes of injectives with a quasi-isomorphism $\rho$ such that the base change map of complexes followed by $\rho$ is a quasi-isomorphism. If restriction along the base $X'\to X$ of the derived pushforward $f_*I$ is bijective on maps from the free sheaf on $T$, then so is restriction along the top arrow on maps into the shifted complexes.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale DerivedCategory
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)
variable (T : SmallEtaleSite X) (I : CochainComplex (SmallEtaleAbelianSheaf Y) ℤ)
  (J : CochainComplex (SmallEtaleAbelianSheaf Y') ℤ) (ρ : (cxPull g').obj I ⟶ J)

theorem WeilConjectures.TraceFormula.Proj.bijective_res_of_bc (hT : IsTerminal T) (d₁ d₂ : ℤ) [I.IsStrictlyGE d₁] [J.IsStrictlyGE d₂]
    [∀ n, Injective (I.X n)] [∀ n, Injective (J.X n)] [QuasiIso ρ]
    [QuasiIso (bcCx h I ≫ (cxPush f').map ρ)]
    (hX : Function.Bijective (mapHom (res g) (VT T) (Q.obj ((cxPush f).obj I)))) :
    Function.Bijective (mapHom (res g') (VT ((smallEtaleBaseChange f).obj T)) (Q.obj I)) := by sorry
