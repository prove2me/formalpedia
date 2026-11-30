-- Prove2me | Theorems.hex_ba.hex_32.Thm_GlobalTheory_T_locallyQuasiFinite_of_unique_geom_points
-- name    : GlobalTheory.T.locallyQuasiFinite_of_unique_geom_points
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:32:17.196271+00:00
-- url     : https://prove2.me/theorems/ba32cd1a-da3d-4793-a41b-121ef8070852
-- title:
--   T: locally Quasi Finite of unique geom points
-- statement:
--   The T construction uses the locally Quasi Finite of unique geom points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyQuasiFiniteOfUniqueGeomPointsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyQuasiFiniteOfUniqueGeomPointsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyQuasiFiniteOfUniqueGeomPoints
import Mathlib
import Definitions.hex_8b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyQuasiFiniteOfUniqueGeomPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.locallyQuasiFinite_of_unique_geom_points : ∀ (X T : Scheme.{0}) (f : X ⟶ T), LocallyOfFiniteType f → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T), ∃! x : Spec (.of Ω) ⟶ X, x ≫ f = t) → LocallyQuasiFinite f := by sorry
