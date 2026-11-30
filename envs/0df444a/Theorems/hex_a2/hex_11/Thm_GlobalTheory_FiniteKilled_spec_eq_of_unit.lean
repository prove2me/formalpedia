-- Prove2me | Theorems.hex_a2.hex_11.Thm_GlobalTheory_FiniteKilled_spec_eq_of_unit
-- name    : GlobalTheory.FiniteKilled.spec_eq_of_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:14.757137+00:00
-- url     : https://prove2.me/theorems/a211ffba-a667-4968-aa3d-b16f6130e726
-- title:
--   Finite Killed: spec eq of unit
-- statement:
--   The Finite Killed construction uses the spec eq of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSubgroupKilledNearPointOfFibre.lean#L188-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSubgroupKilledNearPointOfFibre.lean#L188-L197

import Mathlib
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowSubNsmulMemAugIdealSq
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
set_option autoImplicit false
open GlobalTheory GlobalTheory.FiniteKilled

theorem GlobalTheory.FiniteKilled.spec_eq_of_unit {X : Scheme.{0}} {B : CommRingCat.{0}} (k : X ⟶ Spec B) (α β : B ⟶ B) (b0 : B)
    (hu : IsUnit (((Scheme.ΓSpecIso B).inv ≫ k.appTop).hom b0))
    (h : ∀ b, b0 * (α.hom b - β.hom b) = 0) : k ≫ Spec.map α = k ≫ Spec.map β := by sorry
