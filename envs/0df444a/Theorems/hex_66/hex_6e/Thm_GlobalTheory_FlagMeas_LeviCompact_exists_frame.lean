-- Prove2me | Theorems.hex_66.hex_6e.Thm_GlobalTheory_FlagMeas_LeviCompact_exists_frame
-- name    : GlobalTheory.FlagMeas.LeviCompact.exists_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:47:35.135839+00:00
-- url     : https://prove2.me/theorems/666ee747-6af1-58ff-a09b-32b1ff67d356
-- title:
--   Levi Compact: exists frame
-- statement:
--   The Levi Compact construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeMaximalCompactInterIsotropicFlagLevi.lean#L173-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeMaximalCompactInterIsotropicFlagLevi.lean#L173-L201

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_b4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallBallAsymptoticsPiWeightedStatement
import Definitions.hex_83.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameOfFlagStatement
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompleteIsotropicFrameSignatureEigenvectorsStatement
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBlockDiagUnitaryProductHomStatement
import Definitions.hex_b8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaxCompactInterLeviIffFrameStatement
import Definitions.hex_23.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeMaximalCompactInterIsotropicFlagLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.LeviCompact

theorem GlobalTheory.FlagMeas.LeviCompact.exists_frame : ∀ (n : ℕ) (ε : Fin n → Bool) (p q : ℕ), (univ.filter fun a => ε a = true).card = p → (univ.filter fun a => ε a = false).card = q → ∀ (a : ℕ) (j : Fin a → ℕ) (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), IsIsoFlag ε j W → ∃ (T : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ) (P : Matrix (Fin n) (Fin (p - ∑ i, j i)) ℂ) (Q : Matrix (Fin n) (Fin (q - ∑ i, j i)) ℂ), (∀ i, (T i)ᴴ * T i = 1) ∧ (∀ i k, i ≠ k → (T i)ᴴ * T k = 0) ∧ (∀ i k, (T i)ᴴ * Formalism.REAL.Jm ε * T k = 0) ∧ (∀ i, (T i)ᴴ * P = 0) ∧ (∀ i, (T i)ᴴ * Q = 0) ∧ Pᴴ * P = 1 ∧ Qᴴ * Q = 1 ∧ Formalism.REAL.Jm ε * P = P ∧ Formalism.REAL.Jm ε * Q = -Q ∧ (∑ i, (T i * (T i)ᴴ + Formalism.REAL.Jm ε * T i * (T i)ᴴ * Formalism.REAL.Jm ε)) + P * Pᴴ + Q * Qᴴ = 1 ∧ ∀ (l : Fin (a + 1)) (y : Fin n → ℂ), y ∈ W l ↔ (∑ i ∈ univ.filter (fun i : Fin a => i.val < l.val), T i * (T i)ᴴ) *ᵥ y = y := by sorry
