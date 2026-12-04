-- Prove2me | Theorems.hex_4c.hex_54.Thm_GlobalTheory_FubiniStudyPot_overlap
-- name    : GlobalTheory.FubiniStudyPot.overlap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:51:18.716347+00:00
-- url     : https://prove2.me/theorems/4c540443-4a77-55b9-8bdb-0ee187a808b9
-- title:
--   Fubini Study Pot: overlap
-- statement:
--   The Fubini Study Pot construction uses the overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveAtlasPositivePotential.lean#L46-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveAtlasPositivePotential.lean#L46-L100

import Mathlib
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_5a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogNormPositiveStatement
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FubiniStudyPot
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open scoped ContDiff LinearAlgebra.Projectivization
noncomputable section
variable {n : ℕ} {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.FubiniStudyPot.overlap (B : FinHolAtlas n Y) {N : ℕ} (F : Y → ℙ ℂ (Fin (N + 1) → ℂ)) {W W' : Set Y}
    (hW : IsOpen W) (hW' : IsOpen W') (G G' : Y → Fin (N + 1) → ℂ)
    (hG : ∀ i, B.HoloOn W fun y => G y i) (hG' : ∀ i, B.HoloOn W' fun y => G' y i)
    (hr : ∀ y ∈ W, ∃ h : G y ≠ 0, F y = Projectivization.mk ℂ (G y) h)
    (hr' : ∀ y ∈ W', ∃ h : G' y ≠ 0, F y = Projectivization.mk ℂ (G' y) h)
    (y : Y) (hy : y ∈ W ∩ W') :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∃ H : Y → ℂ, B.HoloOn V H ∧ ∀ z ∈ V ∩ W ∩ W',
      (1 / 2 : ℝ) * Real.log (∑ i, ‖G z i‖ ^ 2) - (1 / 2 : ℝ) * Real.log (∑ i, ‖G' z i‖ ^ 2) =
        (H z).re := by sorry
