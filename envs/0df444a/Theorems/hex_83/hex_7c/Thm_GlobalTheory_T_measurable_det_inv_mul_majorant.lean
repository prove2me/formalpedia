-- Prove2me | Theorems.hex_83.hex_7c.Thm_GlobalTheory_T_measurable_det_inv_mul_majorant
-- name    : GlobalTheory.T.measurable_det_inv_mul_majorant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:14:11.164937+00:00
-- url     : https://prove2.me/theorems/837c25b7-0f37-56ec-a93e-d39073038a1a
-- title:
--   T: measurable det inv mul majorant
-- statement:
--   The T construction uses the measurable det inv mul majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDetInvMulMajorantStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDetInvMulMajorantStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDetInvMulMajorant
import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_d7.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDetInvMulMajorantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.measurable_det_inv_mul_majorant : ∀ (N : ℕ) (a b : ℂ), Measurable (fun p : M22 × ℂ => (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ * jm N p.1 p.2 a b) := by sorry
