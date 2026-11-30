-- Prove2me | Theorems.hex_70.hex_34.Thm_GlobalTheory_FiniteKilled_tmap_tmap
-- name    : GlobalTheory.FiniteKilled.tmap_tmap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:55:54.916306+00:00
-- url     : https://prove2.me/theorems/7034bc2c-824f-4b3c-86c2-0ce080028605
-- title:
--   Finite Killed: tmap tmap
-- statement:
--   The Finite Killed construction uses the tmap tmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSubgroupKilledNearPointOfFibre.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSubgroupKilledNearPointOfFibre.lean#L37-L42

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
noncomputable section
open GlobalTheory GlobalTheory.FiniteKilled
variable {S' : Scheme.{0}} {A B : CommRingCat.{0}} (jU : Spec A ⟶ S') {Z : Over S'}
  (jW : Spec B ⟶ Z.left) (φ : A ⟶ B)
variable {jU jW φ}

theorem GlobalTheory.FiniteKilled.tmap_tmap {R R' R'' : CommRingCat.{0}} {χ : A ⟶ R} {χ' : A ⟶ R'} {χ'' : A ⟶ R''}
    (σ : R ⟶ R') (h : χ ≫ σ = χ') (τ : R' ⟶ R'') (h' : χ' ≫ τ = χ'') :
    tmap jU τ h' ≫ tmap jU σ h = tmap jU (σ ≫ τ) (by rw [← Category.assoc, h, h']) := by sorry
