-- Prove2me | Theorems.hex_8c.hex_59.Thm_GlobalTheory_CompanionTheory_PosYGlobal_stb_sup
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.stb_sup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:47:00.20883+00:00
-- url     : https://prove2.me/theorems/8c59fedf-3e6b-5d05-b604-4bf7114ba5dc
-- title:
--   Pos YGlobal: stb sup
-- statement:
--   The Pos YGlobal construction uses the stb sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L72-L74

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

theorem GlobalTheory.CompanionTheory.PosYGlobal.stb_sup {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hA : Stb d A) (hB : Stb d B) : Stb d (A ⊔ B) := by sorry
