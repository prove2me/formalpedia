-- Prove2me | Theorems.hex_ae.hex_1e.Thm_WeilConjectures_Etale_exists_pullback_hom_eq_zero_of_inverseLimit_eq_zero
-- name    : WeilConjectures.Etale.exists_pullback_hom_eq_zero_of_inverseLimit_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:51.10549+00:00
-- url     : https://prove2.me/theorems/ae1ed3f8-c85c-5884-95f9-c0eda38a3b3b
-- title:
--   A map of constructible sheaves zero on the limit is zero at a stage
-- statement:
--   Let $(D_i)_{i\in I}$ be a cofiltered diagram of schemes with affine transition maps and limit cone $c$ (limit $D=\lim_iD_i$), the $D_i$ quasi-compact and quasi-separated, $i\in I$, $F$, $G$ constructible torsion abelian sheaves on $D_i$, $D_i$ noetherian, and $a:F\to G$. If the pullback of $a$ to $D$ is zero, there is $g:j\to i$ with $(D_j\to D_i)^*a=0$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.10 (tag 09YU), p. 125. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.exists_pullback_hom_eq_zero_of_inverseLimit_eq_zero
    {I : Type} [Category.{0} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) [TopologicalSpace.NoetherianSpace (D.obj i)]
    {F G : SmallEtaleAbelianSheaf (D.obj i)} (a : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G)
    (hzero : (smallEtalePullback (c.π.app i)).map a = 0) :
    ∃ (j : I) (g : j ⟶ i), (smallEtalePullback (D.map g)).map a = 0 := by sorry
