-- Prove2me | Theorems.hex_a4.hex_7f.Thm_P2M_GlobalTheory_CompanionTheory_SplitTwo_q__qAd_71899da128c7
-- name    : P2M_GlobalTheory_CompanionTheory_SplitTwo_q__qAd_71899da128c7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:12:02.202992+00:00
-- url     : https://prove2.me/theorems/a47f7f3d-ac6a-53b6-bb1b-8eca19277cfe
-- title:
--   P2 M Global Theory Companion Theory Split Two q  q Ad 71899da128c7: P2 M Global Theory Companion Theory Split Two q  q Ad 71899da128c7
-- statement:
--   The P2 M Global Theory Companion Theory Split Two q  q Ad 71899da128c7 construction uses the P2 M Global Theory Companion Theory Split Two q  q Ad 71899da128c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L277-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L277-L277

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (v₁ v₂ : InfinitePlace E)
variable {v₁ v₂}

theorem P2M_GlobalTheory_CompanionTheory_SplitTwo_q__qAd_71899da128c7 (h : v₁ ≠ v₂) : q₂ (qAd h) = cV v₂ := by sorry

alias «GlobalTheory».«CompanionTheory».«SplitTwo».«q₂_qAd» := P2M_GlobalTheory_CompanionTheory_SplitTwo_q__qAd_71899da128c7
