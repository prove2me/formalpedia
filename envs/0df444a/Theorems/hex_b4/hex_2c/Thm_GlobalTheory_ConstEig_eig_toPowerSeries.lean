-- Prove2me | Theorems.hex_b4.hex_2c.Thm_GlobalTheory_ConstEig_eig_toPowerSeries
-- name    : GlobalTheory.ConstEig.eig_toPowerSeries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:08.203841+00:00
-- url     : https://prove2.me/theorems/b42c55e0-da2e-5613-bad2-26a468a7f030
-- title:
--   Const Eig: eig to Power Series
-- statement:
--   The Const Eig construction uses the eig to Power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ArcWitnessTangentFamily.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ArcWitnessTangentFamily.lean#L13-L32

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantArcEigenbasisFlatBaseChange
import Definitions.hex_c8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstEig
open Matrix

theorem GlobalTheory.ConstEig.eig_toPowerSeries {A : Type} [CommRing A] {I : Type} {g m : ℕ}
    (M : I → Matrix (Fin g) (Fin g) A) (ρ : I → A) (U : Fin m → Fin g → A)
    (h : ∀ z : Fin g → A, (∀ i, z ᵥ* M i = ρ i • z) → ∃! cf : Fin m → A, z = ∑ k, cf k • U k)
    (w : Fin g → PowerSeries A)
    (hw : ∀ i, w ᵥ* (M i).map (PowerSeries.C (R := A)) = PowerSeries.C (R := A) (ρ i) • w) :
    ∃! cf : Fin m → PowerSeries A, w = ∑ k, cf k • fun j => PowerSeries.C (R := A) (U k j) := by sorry
