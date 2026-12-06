-- Prove2me | Theorems.hex_57.hex_34.Thm_GlobalTheory_T_exists_acris_phi_pow_eigenvector_double_series
-- name    : GlobalTheory.T.exists_acris_phi_pow_eigenvector_double_series
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:25:41.466189+00:00
-- url     : https://prove2.me/theorems/5734d40d-dd56-57af-8b3b-e324b4da08e6
-- title:
--   T: exists acris phi pow eigenvector double series
-- statement:
--   The T construction uses the exists acris phi pow eigenvector double series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAcrisPhiPowEigenvectorDoubleSeriesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAcrisPhiPowEigenvectorDoubleSeriesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_63.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisPhiPowEigenvectorDoubleSeries
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_07.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisPhiPowEigenvectorDoubleSeriesStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_acris_phi_pow_eigenvector_double_series : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (y : ℕ → Fl l), 2 ≤ h → (∀ k, ‖sh (y k)‖ ≤ ‖(l : ℂ_[l])‖) → ∃ w : Acris l, (GlobalTheory.MemLoc.phiA l)^[h] w = (l : Acris l) * w ∧ ∀ (Θ : Acris l →+* ℂ_[l]), (∀ a, ‖Θ a‖ ≤ 1) → (∀ z : Fl l, Θ (algebraMap (Ainf l) (Acris l) (tm z)) = sh z) → ∀ j : ℕ, Θ ((GlobalTheory.MemLoc.phiA l)^[j] w) = abelian₂ h j y := by sorry
