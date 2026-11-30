-- Prove2me | Theorems.hex_4c.hex_09.Thm_GlobalTheory_CompanionTheory_PosYGlobal_orth_of_comp
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.orth_of_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:30.603267+00:00
-- url     : https://prove2.me/theorems/4c09000e-1b5b-5c27-bf4e-77a5806810de
-- title:
--   Pos YGlobal: orth of comp
-- statement:
--   The Pos YGlobal construction uses the orth of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L134-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L134-L142

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosYGlobal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {d : GL (Fin n) E} {m : ℕ} {Wof : (Fin m → SignType) → Submodule E (Fin n → E)}

theorem GlobalTheory.CompanionTheory.PosYGlobal.orth_of_comp (hiso : ∀ e, IsoStab d (Wof e)) (hmono : ∀ e e', SLe e e' → Wof e ≤ Wof e')
    {e f : Fin m → SignType} (h : Comp e f) : Wof e ≤ perpD (conjE E) d (Wof f) := by sorry
