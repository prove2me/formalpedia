-- Prove2me | Theorems.hex_c5.hex_b7.Thm_GlobalTheory_locallyQuasiFinite_of_bijective_geometric_points
-- name    : GlobalTheory.locallyQuasiFinite_of_bijective_geometric_points
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:36.847595+00:00
-- url     : https://prove2.me/theorems/c5b796cc-cd2b-4d1b-8b80-4ba2dd833e31
-- title:
--   Global Theory: locally Quasi Finite of bijective geometric points
-- statement:
--   The Global Theory construction uses the locally Quasi Finite of bijective geometric points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyQuasiFiniteOfUniqueGeomPoints.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyQuasiFiniteOfUniqueGeomPoints.lean#L7-L16

import Mathlib
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyQuasiFiniteOfUniqueGeomPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory

theorem GlobalTheory.locallyQuasiFinite_of_bijective_geometric_points :
    ∀ (X T : Scheme.{0}) (f : X ⟶ T), LocallyOfFiniteType f →
      (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T),
        ∃! x : Spec (.of Ω) ⟶ X, x ≫ f = t) → LocallyQuasiFinite f := by sorry
