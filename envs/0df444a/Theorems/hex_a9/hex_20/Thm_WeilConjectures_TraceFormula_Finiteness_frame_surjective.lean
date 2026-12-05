-- Prove2me | Theorems.hex_a9.hex_20.Thm_WeilConjectures_TraceFormula_Finiteness_frame_surjective
-- name    : WeilConjectures.TraceFormula.Finiteness.frame_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:40.916017+00:00
-- url     : https://prove2.me/theorems/a920dc01-d8f2-5cdd-8fbb-25f35e9235a3
-- title:
--   Every frame comes from the descended cover
-- statement:
--   With $z$ as in `frame_injective`, every frame $f$ of $L$ over an étale $W$ with values in $M_0$ is the restriction of $z$ along some $t:W\to\operatorname{Spec}$`Cf`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_13.hex_7b.Def_WeilConjectures_TraceFormula_FinitenessCoverAffine

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct
open WeilConjectures.Etale WeilConjectures.Etale.Torsor
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]
  [Fintype (AddAut M₀)] [DecidableEq (AddAut M₀)]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {x : M₀ →+ Γs L (obj θ S)}

theorem WeilConjectures.TraceFormula.Finiteness.frame_surjective (hx : IsFrame x) {z : M₀ →+ Γs L (obj θ (Cf hx))}
    (hz : frRes z (pf hx) = zS hx) {W : Z.Etale} (f : M₀ →+ Γs L W) (hf' : IsFrame f) :
    ∃ t : W ⟶ obj θ (Cf hx), frRes z t = f := by sorry
