-- Prove2me | Theorems.hex_b8.hex_ad.Thm_GlobalTheory_T_exists_lift_geometricPoint_of_faithfullyFlat_finiteType
-- name    : GlobalTheory.T.exists_lift_geometricPoint_of_faithfullyFlat_finiteType
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:27:39.786275+00:00
-- url     : https://prove2.me/theorems/b8ad28bf-3802-56f6-ab5c-8373ff126d6f
-- title:
--   T: exists lift geometric Point of faithfully Flat finite Type
-- statement:
--   The T construction uses the exists lift geometric Point of faithfully Flat finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftGeometricPointOfFaithfullyFlatFiniteTyStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftGeometricPointOfFaithfullyFlatFiniteTyStatement.lean#L5-L8

import Mathlib
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGeometricPointOfFaithfullyFlatFiniteTy
import Mathlib
import Definitions.hex_e2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGeometricPointOfFaithfullyFlatFiniteTyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lift_geometricPoint_of_faithfullyFlat_finiteType : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B], Module.FaithfullyFlat A B →
    Algebra.FiniteType A B → ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k),
    ∃ φ' : B →+* k, φ'.comp (algebraMap A B) = φ := by sorry
