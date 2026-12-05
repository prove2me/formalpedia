-- Prove2me | Theorems.hex_8a.hex_b1.Thm_WeilConjectures_Etale_Torsor_exists_lifts_descAlg
-- name    : WeilConjectures.Etale.Torsor.exists_lifts_descAlg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:13:22.137157+00:00
-- url     : https://prove2.me/theorems/8ab11f35-428c-57d0-9725-261ae006878d
-- title:
--   A torsor class lifts over its descended algebra
-- statement:
--   Let $Z\cong\operatorname{Spec}R$ (universe $u$), $S$ a faithfully flat étale $R$-algebra and $x$ a section over $\operatorname{Spec}S$ lifting the global section $s$ of the cokernel of the torsor sequence. Then $s$ lifts over $\operatorname{Spec}C$, where $C$ is the descended algebra of the torsor cocycle of $x$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ): isomorphism classes of $H$-torsors correspond to $H^1(\mathcal C,H)$, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_11.hex_4d.Def_WeilConjectures_Etale_TorsorSection

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Torsor
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {R : Type u} [CommRing R] {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]
  {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {s : ToType ((Sq (X := Z) (coef ι)).X₃.obj.obj (op (topEtale Z)))}
  {x : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ S)))}

theorem WeilConjectures.Etale.Torsor.exists_lifts_descAlg (hx : Lifts s x) :
    ∃ z : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ (Cd hx)))),
      Lifts s z := by sorry
