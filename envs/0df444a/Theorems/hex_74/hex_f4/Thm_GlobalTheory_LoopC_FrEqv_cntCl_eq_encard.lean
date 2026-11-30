-- Prove2me | Theorems.hex_74.hex_f4.Thm_GlobalTheory_LoopC_FrEqv_cntCl_eq_encard
-- name    : GlobalTheory.LoopC.FrEqv.cntCl_eq_encard
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:53:54.319204+00:00
-- url     : https://prove2.me/theorems/74f49d0b-7ae6-5149-ac91-4d826612f6c2
-- title:
--   Fr Eqv: cnt Cl eq encard
-- statement:
--   The Fr Eqv construction uses the cnt Cl eq encard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EncardBiUnionLe.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EncardBiUnionLe.lean#L15-L35

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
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
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrEqv
variable {α : Type} {R : α → α → Prop}

theorem GlobalTheory.LoopC.FrEqv.cntCl_eq_encard (hR : Equivalence R) (X : Set α) :
    cntCl X R = ((fun a => {b | R a b}) '' X).encard := by sorry
