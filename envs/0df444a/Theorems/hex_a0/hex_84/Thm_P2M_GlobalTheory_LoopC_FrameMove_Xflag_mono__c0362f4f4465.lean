-- Prove2me | Theorems.hex_a0.hex_84.Thm_P2M_GlobalTheory_LoopC_FrameMove_Xflag_mono__c0362f4f4465
-- name    : P2M_GlobalTheory_LoopC_FrameMove_Xflag_mono__c0362f4f4465
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:25.262906+00:00
-- url     : https://prove2.me/theorems/a08499c8-fbb7-55dd-90f1-259beae842de
-- title:
--   P2 M Global Theory Loop C Frame Move Xflag mono  c0362f4f4465: P2 M Global Theory Loop C Frame Move Xflag mono  c0362f4f4465
-- statement:
--   The P2 M Global Theory Loop C Frame Move Xflag mono  c0362f4f4465 construction uses the P2 M Global Theory Loop C Frame Move Xflag mono  c0362f4f4465 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsExactGramFrameInTermClass.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsExactGramFrameInTermClass.lean#L38-L39

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_15.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearFormsBoundedRepresentatives
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_c2.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsExactGramFrameInTermClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrameMove
open GlobalTheory.EichlerUnip GlobalTheory.LoopC.FrEqv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
  {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}

theorem P2M_GlobalTheory_LoopC_FrameMove_Xflag_mono__c0362f4f4465 {i j : ℕ} (h : i ≤ j) : Xflag F i ≤ Xflag F j := by sorry

alias «GlobalTheory».«LoopC».«FrameMove».«Xflag_mono'» := P2M_GlobalTheory_LoopC_FrameMove_Xflag_mono__c0362f4f4465
