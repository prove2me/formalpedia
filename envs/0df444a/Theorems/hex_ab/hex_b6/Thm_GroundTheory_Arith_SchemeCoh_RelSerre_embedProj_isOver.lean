-- Prove2me | Theorems.hex_ab.hex_b6.Thm_GroundTheory_Arith_SchemeCoh_RelSerre_embedProj_isOver
-- name    : GroundTheory.Arith.SchemeCoh.RelSerre.embedProj_isOver
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:53:29.847739+00:00
-- url     : https://prove2.me/theorems/abb68226-e50d-54e3-b713-10aae0a0b1dd
-- title:
--   Rel Serre: embed Proj is Over
-- statement:
--   The Rel Serre construction uses the embed Proj is Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/RelSerreAffine.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/RelSerreAffine.lean#L52-L57

import Mathlib
import Definitions.hex_b2.hex_1f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreLocal
import Definitions.hex_2d.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.RelSerre
variable {A : Type u} [CommRing A] {X X' : Scheme.{u}} [X.Over (Spec (.of A))] {N : ℕ}
  (i : X' ⟶ projectiveSpace A N) (ψ : X' ⟶ X)
  (h : i ≫ ProjSpace.toSpecBase A N = ψ ≫ (X ↘ Spec (.of A)))

theorem GroundTheory.Arith.SchemeCoh.RelSerre.embedProj_isOver {V : X.Opens} (hV : IsAffineOpen V) :
    letI := overBase i ψ h hV
    (embedProj i ψ h hV).IsOver (Spec (.of Γ(X, V))) := by sorry
