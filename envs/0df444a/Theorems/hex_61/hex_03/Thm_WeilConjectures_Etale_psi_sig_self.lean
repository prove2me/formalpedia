-- Prove2me | Theorems.hex_61.hex_03.Thm_WeilConjectures_Etale_psi_sig_self
-- name    : WeilConjectures.Etale.psi_sig_self
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:27.790588+00:00
-- url     : https://prove2.me/theorems/6103e399-9e73-5773-9fe9-54fa94951472
-- title:
--   Compatibility of the canonical maps from strict henselizations
-- statement:
--   Let $g:X'\to X$ be étale with $X'$ affine and $s'$ a geometric point of $X'$, so that $(X',s')$ is an affine étale neighbourhood of $g\circ s'$. Then the map $\operatorname{Spec}\mathcal O^{sh}_{X',s'}\to\operatorname{Spec}\mathcal O^{sh}_{X,g\circ s'}$ followed by the canonical map to the neighbourhood $X'$ equals the canonical map $\operatorname{Spec}\mathcal O^{sh}_{X',s'}\to X'$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS), the strict henselization as a colimit over étale neighbourhoods, p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeilConjectures.Etale WeilConjectures.Etale.ShStalk
universe u

theorem WeilConjectures.Etale.psi_sig_self {X X' : Scheme.{u}} (g : X' ⟶ X) [AlgebraicGeometry.Etale g] [IsAffine X']
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X') :
    psi g s' ≫ @sig _ _ _ _ (s' ≫ g)
      (⟨Scheme.Etale.mk g, Over.homMk s' rfl⟩ : Nbhd (s' ≫ g)) ‹IsAffine X'› = tc s' := by sorry
