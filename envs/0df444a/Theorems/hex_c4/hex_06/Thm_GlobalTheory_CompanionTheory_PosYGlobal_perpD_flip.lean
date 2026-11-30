-- Prove2me | Theorems.hex_c4.hex_06.Thm_GlobalTheory_CompanionTheory_PosYGlobal_perpD_flip
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.perpD_flip
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:14:12.111497+00:00
-- url     : https://prove2.me/theorems/c406b0c2-4640-46c8-a8d9-45c03b75362e
-- title:
--   Pos YGlobal: perp D flip
-- statement:
--   The Pos YGlobal construction uses the perp D flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L65-L70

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

theorem GlobalTheory.CompanionTheory.PosYGlobal.perpD_flip {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hB : Stb d B)
    (h : A ≤ perpD (conjE E) d B) : B ≤ perpD (conjE E) d A := by sorry
