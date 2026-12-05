-- Prove2me | Theorems.hex_b1.hex_cf.Thm_WeilConjectures_Etale_TraceFlat_isIso_sectionSupportedUnit_stalk_on
-- name    : WeilConjectures.Etale.TraceFlat.isIso_sectionSupportedUnit_stalk_on
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:04.537157+00:00
-- url     : https://prove2.me/theorems/b1cf8c49-4df0-5726-bbf1-a661fc8d8513
-- title:
--   The section-supported unit is an isomorphism at the graph point
-- statement:
--   Let $d:V\to P$ be open and closed with $p\circ d=\mathrm{id}_V$, $b:P\to C$ with $b\circ d=a$, and $u$ a geometric point of $V$ with algebraically closed field (universe $0$). For every abelian sheaf $G$ on $C_{ét}$, the stalk at $u$ of the section-supported unit $a^{*}G\to p_*b^{*}G$, followed by the component at the graph point $d\circ u$, is an isomorphism.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_c5.hex_71.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMapHeavy
import Mathlib
import Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.isIso_sectionSupportedUnit_stalk_on (G : SmallEtaleAbelianSheaf C) :
    IsIso ((Scheme.pointSmallEtale u).sheafFiber.map ((sectionSupportedUnit d p b a hd ha).app G) ≫
      stalkMap p u ((smallEtalePullback b).obj G) (sectionGraphPoint u d p hd)) := by sorry
