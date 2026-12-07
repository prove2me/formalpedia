-- Prove2me | Theorems.hex_5b.hex_49.Thm_WeilConjectures_CurveTrace_finitePointSections_of_epi
-- name    : WeilConjectures.CurveTrace.finitePointSections_of_epi
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:45:31.181539+00:00
-- url     : https://prove2.me/theorems/5b496fb4-a979-5dfb-8b51-5de4743136ca
-- title:
--   Finite sections at closed points pass to quotients on a curve
-- statement:
--   Let $X$ be integral and smooth of relative dimension $1$ over an algebraically closed field (universe $0$). If $F\to G$ is an epimorphism of étale sheaves and $F$ has finite sections at closed points, so does $G$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
include c

theorem WeilConjectures.CurveTrace.finitePointSections_of_epi {F G : SmallEtaleAbelianSheaf X}
    (φ : F ⟶ G) [Epi φ] (hF : FinitePointSections F) : FinitePointSections G := by sorry
