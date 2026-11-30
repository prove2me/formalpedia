-- Prove2me | Theorems.hex_6f.hex_60.Thm_P2M_GlobalTheory_CompanionTheory_PosYGlobal_logSize_nonneg__c5045f41706f
-- name    : P2M_GlobalTheory_CompanionTheory_PosYGlobal_logSize_nonneg__c5045f41706f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:09:50.836453+00:00
-- url     : https://prove2.me/theorems/6f607271-98e0-5424-bac8-31fd7fbd04fe
-- title:
--   P2 M Global Theory Companion Theory Pos YGlobal log Size nonneg  c5045f41706f: P2 M Global Theory Companion Theory Pos YGlobal log Size nonneg  c5045f41706f
-- statement:
--   The P2 M Global Theory Companion Theory Pos YGlobal log Size nonneg  c5045f41706f construction uses the P2 M Global Theory Companion Theory Pos YGlobal log Size nonneg  c5045f41706f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L250-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L250-L253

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

theorem P2M_GlobalTheory_CompanionTheory_PosYGlobal_logSize_nonneg__c5045f41706f (g : GA E n) : 0 ≤ logSize g := by sorry

alias «GlobalTheory».«CompanionTheory».«PosYGlobal».«logSize_nonneg'» := P2M_GlobalTheory_CompanionTheory_PosYGlobal_logSize_nonneg__c5045f41706f
