-- Prove2me | Theorems.hex_63.hex_05.Thm_GlobalTheory_TateEigen_exists_pow_near_one
-- name    : GlobalTheory.TateEigen.exists_pow_near_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:15:24.706952+00:00
-- url     : https://prove2.me/theorems/6305f276-5107-5d6f-af12-3cda173fd4bb
-- title:
--   Tate Eigen: exists pow near one
-- statement:
--   The Tate Eigen construction uses the exists pow near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateCharacterFiniteOnInertiaOfEigenvector.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateCharacterFiniteOnInertiaOfEigenvector.lean#L23-L37

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_b5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AxLemmaPadicComplexFixedElementApproximationStatement
import Definitions.hex_c0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAlgHomSubDvdOfXDvdStatement
import Definitions.hex_95.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateEstimateGaloisEigenvectorCLTateStatement
import Definitions.hex_d8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPartialTraceGeometricLeStatement
import Definitions.hex_46.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowPrimePowSubOneStatement
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateCharacterFiniteOnInertiaOfEigenvector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.TateEigen
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.TateEigen.exists_pow_near_one (k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ u : ℤ_[l]ˣ, ‖((u ^ N : ℤ_[l]ˣ) : ℤ_[l]) - 1‖ ≤ ‖((l : ℕ) : ℤ_[l])‖ ^ k := by sorry
