-- Prove2me | Theorems.hex_55.hex_68.Thm_WeilConjectures_TraceFormula_Noether_bijective_pointsToFixed
-- name    : WeilConjectures.TraceFormula.Noether.bijective_pointsToFixed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:52:11.918026+00:00
-- url     : https://prove2.me/theorems/5568c773-14bf-51ee-bef4-648f11c0edb8
-- title:
--   Points over a subfield correspond to fixed points
-- statement:
--   If the fixed field of $\varphi$ is finite with at most $|E|$ elements, the map from $E$-points to $\varphi$-fixed $K$-points is bijective.
-- source:
--   Auxiliary lemma of this formalization (point counting, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_03.hex_79.Def_WeilConjectures_TraceFormula_NoetherCountField
import Definitions.hex_34.hex_9c.Def_WeilConjectures_TraceFormula_NoetherFixedDescent

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Noether
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  (φ : K →+* K) (j : E →+* K) (hjk : ∀ a : k, j (algebraMap k E a) = algebraMap k K a)
  (hj : ∀ a, φ (j a) = j a) {X : Scheme.{0}} (c : X ⟶ Spec (.of k))

theorem WeilConjectures.TraceFormula.Noether.bijective_pointsToFixed [Finite (fixedField φ)]
    (hcard : Nat.card (fixedField φ) ≤ Nat.card E) :
    Function.Bijective (pointsToFixed φ j hjk hj c) := by sorry
