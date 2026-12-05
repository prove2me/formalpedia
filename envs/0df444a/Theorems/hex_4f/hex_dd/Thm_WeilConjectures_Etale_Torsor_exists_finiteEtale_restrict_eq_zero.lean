-- Prove2me | Theorems.hex_4f.hex_dd.Thm_WeilConjectures_Etale_Torsor_exists_finiteEtale_restrict_eq_zero
-- name    : WeilConjectures.Etale.Torsor.exists_finiteEtale_restrict_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:24.616982+00:00
-- url     : https://prove2.me/theorems/4fddc32f-9be7-5d8d-a461-a171d500966b
-- title:
--   $H^1$ of a finite constant sheaf on an affine scheme dies on a finite étale cover
-- statement:
--   Let $Z\cong\operatorname{Spec}R$ (universe $u$) and $A$ a finite abelian group. Every class $\xi\in H^1(Z_{ét},\underline A)$ vanishes after pullback to $\operatorname{Spec}C$ for some finite, faithfully flat, étale $R$-algebra $C$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ): isomorphism classes of $H$-torsors correspond to $H^1(\mathcal C,H)$, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_e4.hex_e2.Def_WeilConjectures_Etale_TorsorSpec

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Torsor
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)

theorem WeilConjectures.Etale.Torsor.exists_finiteEtale_restrict_eq_zero (A : Ab.{u + 1}) [Finite A]
    (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology Z) (topEtale Z))
      (const Z A) 1) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C),
      Module.Finite R C ∧ Module.FaithfullyFlat R C ∧
      (Ext.mk₀ ((freeSheafFunctor (Scheme.smallEtaleTopology Z)).map
        (toTop (obj θ C)))).comp ξ (zero_add 1) = 0 := by sorry
