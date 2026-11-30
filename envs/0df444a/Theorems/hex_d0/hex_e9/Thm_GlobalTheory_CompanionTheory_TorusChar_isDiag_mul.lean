-- Prove2me | Theorems.hex_d0.hex_e9.Thm_GlobalTheory_CompanionTheory_TorusChar_isDiag_mul
-- name    : GlobalTheory.CompanionTheory.TorusChar.isDiag_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:26:25.458588+00:00
-- url     : https://prove2.me/theorems/d0e9b56c-ff00-5a70-8702-efccad0c7982
-- title:
--   Torus Char: is Diag mul
-- statement:
--   The Torus Char construction uses the is Diag mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L45-L48

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusChar
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.CompanionTheory.TorusChar.isDiag_mul {n : ℕ} {g k : GL (Fin n) L} (h : IsDiagM g) (h' : IsDiagM k) : IsDiagM (g * k) := by sorry
