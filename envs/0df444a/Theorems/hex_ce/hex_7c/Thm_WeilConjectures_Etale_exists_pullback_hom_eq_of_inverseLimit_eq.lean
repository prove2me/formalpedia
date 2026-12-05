-- Prove2me | Theorems.hex_ce.hex_7c.Thm_WeilConjectures_Etale_exists_pullback_hom_eq_of_inverseLimit_eq
-- name    : WeilConjectures.Etale.exists_pullback_hom_eq_of_inverseLimit_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:50.81086+00:00
-- url     : https://prove2.me/theorems/ce7c6be8-51a1-5243-92cd-7fec93070f09
-- title:
--   Two maps of constructible sheaves equal on the limit are equal at a stage
-- statement:
--   Let $(D_i)_{i\in I}$ be a cofiltered diagram of schemes with affine transition maps and limit cone $c$ (limit $D=\lim_iD_i$), the $D_i$ quasi-compact and quasi-separated, $i\in I$, $F$, $G$ constructible torsion abelian sheaves on $D_i$, $D_i$ noetherian, and $a,b:F\to G$. If the pullbacks of $a$ and $b$ to $D$ agree, there is $g:j\to i$ with $(D_j\to D_i)^*a=(D_j\to D_i)^*b$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.10 (tag 09YU), p. 125. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.exists_pullback_hom_eq_of_inverseLimit_eq
    {I : Type} [Category.{0} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) [TopologicalSpace.NoetherianSpace (D.obj i)]
    {F G : SmallEtaleAbelianSheaf (D.obj i)} (a b : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G)
    (heq : (smallEtalePullback (c.π.app i)).map a =
      (smallEtalePullback (c.π.app i)).map b) :
    ∃ (j : I) (g : j ⟶ i), (smallEtalePullback (D.map g)).map a =
      (smallEtalePullback (D.map g)).map b := by sorry
