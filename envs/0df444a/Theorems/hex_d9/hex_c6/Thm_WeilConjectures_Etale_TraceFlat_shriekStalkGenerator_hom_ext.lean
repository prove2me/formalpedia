-- Prove2me | Theorems.hex_d9.hex_c6.Thm_WeilConjectures_Etale_TraceFlat_shriekStalkGenerator_hom_ext
-- name    : WeilConjectures.Etale.TraceFlat.shriekStalkGenerator_hom_ext
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:08:11.562159+00:00
-- url     : https://prove2.me/theorems/d9c6ffd8-c0eb-5f40-a3ec-8cafa127a094
-- title:
--   The stalk generators span the stalk of $j_!G$
-- statement:
--   For $j:U\to X$ étale (universe $0$), a geometric point $s$ of $X$ with separably closed field and $G$ on $U_{ét}$, two maps out of $(j_!G)_s$ agreeing on every stalk generator $G_t\to(j_!G)_s$, $t$ a lift of $s$, are equal.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_8a.Def_WeilConjectures_Etale_TraceFlatShriekStalkGenerator

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
variable {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
  {K : Type} [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ X)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.shriekStalkGenerator_hom_ext (G : SmallEtaleAbelianSheaf U)
    {A : Ab.{1}} {r q : (Scheme.pointSmallEtale s).sheafFiber.obj ((shriek j).obj G) ⟶ A}
    (h : ∀ t : FibPt j s, shriekStalkGenerator j s t G ≫ r = shriekStalkGenerator j s t G ≫ q) :
    r = q := by sorry
