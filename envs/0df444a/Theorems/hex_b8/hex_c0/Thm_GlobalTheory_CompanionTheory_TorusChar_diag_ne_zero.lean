-- Prove2me | Theorems.hex_b8.hex_c0.Thm_GlobalTheory_CompanionTheory_TorusChar_diag_ne_zero
-- name    : GlobalTheory.CompanionTheory.TorusChar.diag_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:27:48.764052+00:00
-- url     : https://prove2.me/theorems/b8c019dd-07c7-53df-bfd8-9f17ca107e94
-- title:
--   Torus Char: diag ne zero
-- statement:
--   The Torus Char construction uses the diag ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L19-L28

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

theorem GlobalTheory.CompanionTheory.TorusChar.diag_ne_zero {n : ℕ} {g : GL (Fin n) L} (h : IsDiagM g) (i : Fin n) :
    (g : Matrix (Fin n) (Fin n) L) i i ≠ 0 := by sorry
