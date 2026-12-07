-- Prove2me | Theorems.hex_97.hex_b5.Thm_WeilConjectures_CurveTrace_finite_H_closed_finite_of_point_sections
-- name    : WeilConjectures.CurveTrace.finite_H_closed_finite_of_point_sections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:47.691156+00:00
-- url     : https://prove2.me/theorems/97b518b4-48ff-5f60-8dcf-13d78ccdc9a7
-- title:
--   Pushforwards from a finite closed subscheme have finite cohomology
-- statement:
--   Let $X$ be integral and smooth of relative dimension $1$ over an algebraically closed $k$ (universe $0$), $i:Z\to X$ a closed immersion with $Z$ finite over $k$, and $G$ a sheaf on $Z_{ét}$. If $i_*G$ has finite sections at closed points, then $H^q(X,i_*G)$ is finite for every $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 83.5 (tag 0A5D): the statements of Situation 83.1 pass to pushforwards along finite morphisms, p. 154. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_18.hex_ac.Def_WeilConjectures_CurveTrace_PerfectFiniteSupport

open WeilConjectures
open WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}}
variable {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
include c

theorem WeilConjectures.CurveTrace.finite_H_closed_finite_of_point_sections (G : SmallEtaleAbelianSheaf Z)
    (hpt : FinitePointSections ((smallEtalePushforward i).obj G)) (q : ℕ) :
    Finite (((smallEtalePushforward i).obj G).H q) := by sorry
