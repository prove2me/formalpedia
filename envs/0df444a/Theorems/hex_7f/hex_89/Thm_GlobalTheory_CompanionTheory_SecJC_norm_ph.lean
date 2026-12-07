-- Prove2me | Theorems.hex_7f.hex_89.Thm_GlobalTheory_CompanionTheory_SecJC_norm_ph
-- name    : GlobalTheory.CompanionTheory.SecJC.norm_ph
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:32.03891+00:00
-- url     : https://prove2.me/theorems/7f89b490-1c52-514a-8ee3-1ab70febf375
-- title:
--   Sec JC: norm ph
-- statement:
--   The Sec JC construction uses the norm ph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegrandOfBound.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegrandOfBound.lean#L13-L17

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

theorem GlobalTheory.CompanionTheory.SecJC.norm_ph (n : ℤ) {z : ℂ} (hz : z ≠ 0) : ‖ph n z‖ = 1 := by sorry
