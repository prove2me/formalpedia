-- Prove2me | Theorems.hex_8b.hex_54.Thm_GlobalTheory_CompanionTheory_SecJC_measurable_rowv
-- name    : GlobalTheory.CompanionTheory.SecJC.measurable_rowv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:57.974468+00:00
-- url     : https://prove2.me/theorems/8b544e81-33a5-5359-bd01-90e01d881fc2
-- title:
--   Sec JC: measurable rowv
-- statement:
--   The Sec JC construction uses the measurable rowv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegrandOfBound.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegrandOfBound.lean#L47-L58

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_71.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightTranslate
import Definitions.hex_9a.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumeSingularMatricesZero
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecJC

theorem GlobalTheory.CompanionTheory.SecJC.measurable_rowv :
    Measurable (fun q : (M22 × ℂ) × ((Fin 2 → ℂ) × ℂ) => rowv q.1.2 q.2.2 (Matrix.of q.1.1)) := by sorry
