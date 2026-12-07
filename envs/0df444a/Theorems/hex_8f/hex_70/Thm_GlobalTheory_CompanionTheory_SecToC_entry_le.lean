-- Prove2me | Theorems.hex_8f.hex_70.Thm_GlobalTheory_CompanionTheory_SecToC_entry_le
-- name    : GlobalTheory.CompanionTheory.SecToC.entry_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:07:11.029713+00:00
-- url     : https://prove2.me/theorems/8f70e1aa-1892-4f0b-9495-94bfd7f4e336
-- title:
--   Sec To C: entry le
-- statement:
--   The Sec To C construction uses the entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L190-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L190-L206

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B

theorem GlobalTheory.CompanionTheory.SecToC.entry_le (o : GL (Fin 3) ℂ) (ho : o ∈ Ad3.K.U3) (i j : Fin 3) :
    ‖(o : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ≤ 1 := by sorry
