-- Prove2me | Theorems.hex_8e.hex_6f.Thm_GlobalTheory_CompanionTheory_PosYGlobal_perpD_anti
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.perpD_anti
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:49:39.39105+00:00
-- url     : https://prove2.me/theorems/8e6fb4e3-6cc4-5c4c-9d83-6fc0338cd079
-- title:
--   Pos YGlobal: perp D anti
-- statement:
--   The Pos YGlobal construction uses the perp D anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L61-L63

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

theorem GlobalTheory.CompanionTheory.PosYGlobal.perpD_anti (d : GL (Fin n) E) {A B : Submodule E (Fin n → E)} (h : A ≤ B) :
    perpD (conjE E) d B ≤ perpD (conjE E) d A := by sorry
