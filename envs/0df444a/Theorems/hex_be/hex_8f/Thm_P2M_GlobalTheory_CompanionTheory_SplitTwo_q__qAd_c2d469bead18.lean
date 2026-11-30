-- Prove2me | Theorems.hex_be.hex_8f.Thm_P2M_GlobalTheory_CompanionTheory_SplitTwo_q__qAd_c2d469bead18
-- name    : P2M_GlobalTheory_CompanionTheory_SplitTwo_q__qAd_c2d469bead18
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:12:03.093139+00:00
-- url     : https://prove2.me/theorems/be8f1139-e747-50e0-ba96-19d96ae11a09
-- title:
--   P2 M Global Theory Companion Theory Split Two q  q Ad c2d469bead18: P2 M Global Theory Companion Theory Split Two q  q Ad c2d469bead18
-- statement:
--   The P2 M Global Theory Companion Theory Split Two q  q Ad c2d469bead18 construction uses the P2 M Global Theory Companion Theory Split Two q  q Ad c2d469bead18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L275-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L275-L275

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

theorem P2M_GlobalTheory_CompanionTheory_SplitTwo_q__qAd_c2d469bead18 (h : v₁ ≠ v₂) : q₁ (qAd h) = cV v₁ := by sorry

alias «GlobalTheory».«CompanionTheory».«SplitTwo».«q₁_qAd» := P2M_GlobalTheory_CompanionTheory_SplitTwo_q__qAd_c2d469bead18
