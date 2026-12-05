-- Prove2me | Theorems.hex_d8.hex_28.Thm_WeilConjectures_TraceFormula_Finiteness_suppIn_shriek
-- name    : WeilConjectures.TraceFormula.Finiteness.suppIn_shriek
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:11:06.219085+00:00
-- url     : https://prove2.me/theorems/d828ef86-d8b0-586c-8eb0-e5453946aa3b
-- title:
--   Removing one point from the support by extension by zero
-- statement:
--   Let $i:Z\to X$ be a closed immersion with image $\{x\}$ and $j$ its open complement. If $T$ is supported in $S\cup\{x\}$, then $j_!j^*T$ is supported in $S$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_71.hex_78.Def_WeilConjectures_TraceFormula_FinitenessCdCurveFinSupp

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}}
set_option maxHeartbeats 800000

theorem WeilConjectures.TraceFormula.Finiteness.suppIn_shriek {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] {x : X}
    (hi : Set.range i = {x}) {S : Set X} {T : SmallEtaleAbelianSheaf X}
    (hT : SuppIn T (insert x S)) :
    SuppIn ((shriek (jCompl i)).obj ((restr (jCompl i)).obj T)) S := by sorry
