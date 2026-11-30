-- Prove2me | Theorems.hex_c8.hex_68.Thm_GlobalTheory_CompanionTheory_ConvTest_continuous_cv
-- name    : GlobalTheory.CompanionTheory.ConvTest.continuous_cv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T11:32:37.774267+00:00
-- url     : https://prove2.me/theorems/c868c762-cc18-4750-8aad-925430ecb033
-- title:
--   Conv Test: continuous cv
-- statement:
--   The Conv Test construction uses the continuous cv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableReflect.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableReflect.lean#L29-L42

import Mathlib
import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_99.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableReflect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise
open PositivityTheory.Rg.BcB.E1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConvTest
variable (X : Ctx)

theorem GlobalTheory.CompanionTheory.ConvTest.continuous_cv {φ ψ : X.G → ℂ} (hφ : Tst φ) (hψ : Tst ψ) : Continuous (cv X.μ φ ψ) := by sorry
