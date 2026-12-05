-- Prove2me | Theorems.hex_9e.hex_eb.Thm_WeilConjectures_Etale_TraceFlat_sectionSupportedUnit_stalk_off
-- name    : WeilConjectures.Etale.TraceFlat.sectionSupportedUnit_stalk_off
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:00.894175+00:00
-- url     : https://prove2.me/theorems/9eeb9d19-d9f2-5971-b20b-f84af04fbbd4
-- title:
--   The section-supported unit vanishes at fibre points off the section
-- statement:
--   Let $d:V\to P$ be open and closed with $p\circ d=\mathrm{id}_V$ and $b\circ d=a$ (universe $0$), $s$ a geometric point of $V$ with separably closed field and $t$ a fibre point of $p$ over $s$ outside $d(V)$. For every abelian sheaf $G$ on $C_{ét}$, the stalk at $s$ of the section-supported unit followed by the component at $t$ is zero.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_c5.hex_71.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMapHeavy
import Mathlib

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.sectionSupportedUnit_stalk_off {K : Type} [Field K] [IsSepClosed K]
    (s : Spec (.of K) ⟶ V) (t : FibPt p s) (ht : t.val default ∉ Set.range d)
    (G : SmallEtaleAbelianSheaf C) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((sectionSupportedUnit d p b a hd ha).app G) ≫
      stalkMap p s ((smallEtalePullback b).obj G) t = 0 := by sorry
