-- Prove2me | Theorems.hex_ca.hex_ca.Thm_P2M_GlobalTheory_LoopC_FrEqv_encard_biUnion_le__b3a192d3499f
-- name    : P2M_GlobalTheory_LoopC_FrEqv_encard_biUnion_le__b3a192d3499f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:11:47.580134+00:00
-- url     : https://prove2.me/theorems/caca990d-94f7-5e5e-ade7-88a0713e0323
-- title:
--   P2 M Global Theory Loop C Fr Eqv encard bi Union le  b3a192d3499f: P2 M Global Theory Loop C Fr Eqv encard bi Union le  b3a192d3499f
-- statement:
--   The P2 M Global Theory Loop C Fr Eqv encard bi Union le  b3a192d3499f construction uses the P2 M Global Theory Loop C Fr Eqv encard bi Union le  b3a192d3499f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EncardBiUnionLe.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EncardBiUnionLe.lean#L37-L43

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

theorem P2M_GlobalTheory_LoopC_FrEqv_encard_biUnion_le__b3a192d3499f {ι β : Type} (s : Finset ι) (Y : ι → Set β) :
    (⋃ i ∈ s, Y i).encard ≤ ∑ i ∈ s, (Y i).encard := by sorry

alias «GlobalTheory».«LoopC».«FrEqv».«encard_biUnion_le'» := P2M_GlobalTheory_LoopC_FrEqv_encard_biUnion_le__b3a192d3499f
