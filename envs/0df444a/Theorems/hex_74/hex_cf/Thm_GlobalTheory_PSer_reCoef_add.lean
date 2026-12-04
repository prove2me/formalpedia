-- Prove2me | Theorems.hex_74.hex_cf.Thm_GlobalTheory_PSer_reCoef_add
-- name    : GlobalTheory.PSer.reCoef_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:45.918485+00:00
-- url     : https://prove2.me/theorems/74cf62a2-410d-5d1e-8ed0-7853b690514b
-- title:
--   PSer: re Coef add
-- statement:
--   The PSer construction uses the re Coef add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoeffHasSumUntiltFrobeniusCombination.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoeffHasSumUntiltFrobeniusCombination.lean#L19-L29

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_10.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobeniusStatement
import Definitions.hex_a2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffHasSumUntiltFrobeniusCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.reCoef_add (l : ℕ) [Fact l.Prime] (h : ℕ) (hh : 1 ≤ h) (μ : Fin h → ℂ_[l]) (k : ℤ) :
    reCoef l h hh μ k = (l : ℂ_[l]) * reCoef l h hh μ (k + h) := by sorry
