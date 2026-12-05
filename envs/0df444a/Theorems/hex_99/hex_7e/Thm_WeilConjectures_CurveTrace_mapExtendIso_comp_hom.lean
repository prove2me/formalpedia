-- Prove2me | Theorems.hex_99.hex_7e.Thm_WeilConjectures_CurveTrace_mapExtendIso_comp_hom
-- name    : WeilConjectures.CurveTrace.mapExtendIso_comp_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:35:46.864297+00:00
-- url     : https://prove2.me/theorems/997e5157-7e06-4e7d-bb9c-c86911641f88
-- title:
--   Extension of complexes from $\mathbb N$ to $\mathbb Z$ commutes with composite functors
-- statement:
--   Let $F:\mathcal C\to\mathcal D$, $G:\mathcal D\to\mathcal E$ be additive functors between preadditive categories with zero objects and $K$ a cochain complex in $\mathcal C$ indexed by $\mathbb N$. The comparison isomorphism `mapExtendIso` between applying $G\circ F$ to the extension of $K$ to $\mathbb Z$ and extending $(G\circ F)(K)$ is the composite of $G$ applied to the comparison for $F$ and the comparison for $G$ at $F(K)$.
-- source:
--   Auxiliary lemma of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor

open WeilConjectures
open WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] (K : CochainComplex C ℕ)

theorem WeilConjectures.CurveTrace.mapExtendIso_comp_hom :
    (mapExtendIso (F ⋙ G) K).hom =
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (mapExtendIso F K).hom ≫
        (mapExtendIso G ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K)).hom := by sorry
