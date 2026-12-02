-- Prove2me | Theorems.hex_94.hex_cb.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_IsSgU_det_toBlocks___ne_zero_ede7fde9cfb7
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_IsSgU_det_toBlocks___ne_zero_ede7fde9cfb7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T17:31:23.87193+00:00
-- url     : https://prove2.me/theorems/94cb9685-04ef-5e6b-bfda-3cfab9233240
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Dict Is Sg U det to Blocks   ne zero ede7fde9cfb7: P2 M Global Theory Companion Theory Ar Cusp Dict Is Sg U det to Blocks   ne zero ede7fde9cfb7
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Dict Is Sg U det to Blocks   ne zero ede7fde9cfb7 construction uses the P2 M Global Theory Companion Theory Ar Cusp Dict Is Sg U det to Blocks   ne zero ede7fde9cfb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BallMobiusZeroContinuous.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BallMobiusZeroContinuous.lean#L17-L40

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_6b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusZeroContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open Matrix GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_IsSgU_det_toBlocks___ne_zero_ede7fde9cfb7 {u : Matrix (Sg j j') (Sg j j') ℂ} (hu : IsSgU u) :
    u.toBlocks₁₁.det ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«Dict».«IsSgU».«det_toBlocks₁₁_ne_zero» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_IsSgU_det_toBlocks___ne_zero_ede7fde9cfb7
