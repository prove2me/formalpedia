-- Prove2me | Theorems.hex_6a.hex_08.Thm_GlobalTheory_T_class_zero_of_geometric_points
-- name    : GlobalTheory.T.class_zero_of_geometric_points
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:54:18.361131+00:00
-- url     : https://prove2.me/theorems/6a08d559-c0e5-438c-8d3b-75b9286ec273
-- title:
--   T: class zero of geometric points
-- statement:
--   The T construction uses the class zero of geometric points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassZeroOfGeometricPoints.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassZeroOfGeometricPoints.lean#L8-L9

import Mathlib
import Definitions.hex_c0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPrimitiveVectorCompactRescale
import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassZeroOfGeometricPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.class_zero_of_geometric_points : ∀ (q : ℕ) [NeZero q] (R : Type) [CommRing R], IsUnit (q : R) → ∀ (j : ℤ) (a : Ht q (sp R) 0 j), (∀ (K : Type) [Field K] [IsAlgClosed K] (f : R →+* K), pull _ (spMap f) _ 0 a = 0) → a = 0 := by sorry
