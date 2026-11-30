-- Prove2me | Theorems.hex_8f.hex_3a.Thm_GlobalTheory_CompanionTheory_PosYGlobal_iso_sup
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.iso_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:30.715398+00:00
-- url     : https://prove2.me/theorems/8f3ac0da-d294-5ac8-ae3e-fe7e8e43b6f4
-- title:
--   Pos YGlobal: iso sup
-- statement:
--   The Pos YGlobal construction uses the iso sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L109-L114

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

theorem GlobalTheory.CompanionTheory.PosYGlobal.iso_sup {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hA : IsoStab d A) (hB : IsoStab d B)
    (h : A ≤ perpD (conjE E) d B) : IsoStab d (A ⊔ B) := by sorry
