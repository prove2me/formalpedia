-- Prove2me | Theorems.hex_b9.hex_70.Thm_GlobalTheory_CompanionTheory_MajC_eta_eq_inv_det
-- name    : GlobalTheory.CompanionTheory.MajC.eta_eq_inv_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:49.020086+00:00
-- url     : https://prove2.me/theorems/b970294e-7634-5505-83e3-ed7b173d3085
-- title:
--   Maj C: eta eq inv det
-- statement:
--   The Maj C construction uses the eta eq inv det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDetInvMulMajorant.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDetInvMulMajorant.lean#L23-L27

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

theorem GlobalTheory.CompanionTheory.MajC.eta_eq_inv_det (h : M22) (j : Fin 2) :
    eta h j = ((Matrix.of h).det)⁻¹ * (![-h 1 0, h 0 0] j) := by sorry
