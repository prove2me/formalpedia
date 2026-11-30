-- Prove2me | Theorems.hex_95.hex_40.Thm_GlobalTheory_CompanionTheory_TorusChar_diag_rel
-- name    : GlobalTheory.CompanionTheory.TorusChar.diag_rel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:27:00.959159+00:00
-- url     : https://prove2.me/theorems/95401f2c-9f29-5e0e-aaaa-2cd9bbfac72c
-- title:
--   Torus Char: diag rel
-- statement:
--   The Torus Char construction uses the diag rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryCharacterFacts.lean#L102-L110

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
variable {σ : L →+* L} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.TorusChar.diag_rel {t : GU σ n} (ht : IsDiagM (t : GL (Fin n) L)) {i j : Fin n}
    (hij : i.val + j.val + 1 = n) :
    σ (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i) *
      ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) j j = 1 := by sorry
