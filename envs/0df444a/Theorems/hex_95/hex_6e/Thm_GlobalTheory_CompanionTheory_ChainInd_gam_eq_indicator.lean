-- Prove2me | Theorems.hex_95.hex_6e.Thm_GlobalTheory_CompanionTheory_ChainInd_gam_eq_indicator
-- name    : GlobalTheory.CompanionTheory.ChainInd.gam_eq_indicator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:52:30.897892+00:00
-- url     : https://prove2.me/theorems/956ecaff-dfdd-5fe6-8660-1471d142f772
-- title:
--   Chain Ind: gam eq indicator
-- statement:
--   The Chain Ind construction uses the gam eq indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L226-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L226-L270

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainInd
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.ChainInd.gam_eq_indicator : ∀ m : ℕ, ∀ (y : (Fin m → SignType) → ℝ) a, PosFam y →
    gam y a = Set.indicator {a | ∀ e, sdot e a ≤ y e} 1 a := by sorry
