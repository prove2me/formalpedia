-- Prove2me | Theorems.hex_57.hex_c6.Thm_GlobalTheory_CompanionTheory_SecJC_measurable_inn
-- name    : GlobalTheory.CompanionTheory.SecJC.measurable_inn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:24.8018+00:00
-- url     : https://prove2.me/theorems/57c630fc-fa55-5949-bb7e-8e2ec9b470a0
-- title:
--   Sec JC: measurable inn
-- statement:
--   The Sec JC construction uses the measurable inn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegrandOfBound.lean#L60-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegrandOfBound.lean#L60-L75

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

theorem GlobalTheory.CompanionTheory.SecJC.measurable_inn (Ψ : Sw) (g : GL (Fin 3) ℂ) :
    Measurable (fun p : M22 × ℂ => inn Ψ g (Matrix.of p.1) p.2) := by sorry
