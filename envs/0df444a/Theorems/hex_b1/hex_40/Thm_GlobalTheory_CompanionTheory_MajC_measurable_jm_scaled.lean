-- Prove2me | Theorems.hex_b1.hex_40.Thm_GlobalTheory_CompanionTheory_MajC_measurable_jm_scaled
-- name    : GlobalTheory.CompanionTheory.MajC.measurable_jm_scaled
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:34.978384+00:00
-- url     : https://prove2.me/theorems/b140e71b-42f1-5b4d-ab1b-ab33b414d89b
-- title:
--   Maj C: measurable jm scaled
-- statement:
--   The Maj C construction uses the measurable jm scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDetInvMulMajorant.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDetInvMulMajorant.lean#L39-L57

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_3a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDetInvMulMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC

theorem GlobalTheory.CompanionTheory.MajC.measurable_jm_scaled (N : ℕ) (a b : ℂ) :
    Measurable (fun p : M22 × ℂ => (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ * jm N p.1 p.2 a b) := by sorry
