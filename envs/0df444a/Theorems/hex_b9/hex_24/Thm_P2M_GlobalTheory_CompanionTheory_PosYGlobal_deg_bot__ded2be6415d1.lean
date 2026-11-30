-- Prove2me | Theorems.hex_b9.hex_24.Thm_P2M_GlobalTheory_CompanionTheory_PosYGlobal_deg_bot__ded2be6415d1
-- name    : P2M_GlobalTheory_CompanionTheory_PosYGlobal_deg_bot__ded2be6415d1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:09:46.579523+00:00
-- url     : https://prove2.me/theorems/b924f35d-4b85-534c-b628-ad387fa1dcdc
-- title:
--   P2 M Global Theory Companion Theory Pos YGlobal deg bot  ded2be6415d1: P2 M Global Theory Companion Theory Pos YGlobal deg bot  ded2be6415d1
-- statement:
--   The P2 M Global Theory Companion Theory Pos YGlobal deg bot  ded2be6415d1 construction uses the P2 M Global Theory Companion Theory Pos YGlobal deg bot  ded2be6415d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L255-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L255-L259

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

theorem P2M_GlobalTheory_CompanionTheory_PosYGlobal_deg_bot__ded2be6415d1 (x : GA E n) : deg x (⊥ : Submodule E (Fin n → E)) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«PosYGlobal».«deg_bot'» := P2M_GlobalTheory_CompanionTheory_PosYGlobal_deg_bot__ded2be6415d1
