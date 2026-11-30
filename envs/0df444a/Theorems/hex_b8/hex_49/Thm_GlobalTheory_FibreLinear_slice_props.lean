-- Prove2me | Theorems.hex_b8.hex_49.Thm_GlobalTheory_FibreLinear_slice_props
-- name    : GlobalTheory.FibreLinear.slice_props
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:32:57.465096+00:00
-- url     : https://prove2.me/theorems/b8491984-92d0-474e-8357-f09cd9a3d9f5
-- title:
--   Fibre Linear: slice props
-- statement:
--   The Fibre Linear construction uses the slice props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankPartialIntegrationProjection.lean#L10-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankPartialIntegrationProjection.lean#L10-L46

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FibreLinear

theorem GlobalTheory.FibreLinear.slice_props {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {g : X × Y → ℂ}
    (hlc : IsLocallyConstant g) (hcs : HasCompactSupport g) :
    (∀ x, IsLocallyConstant (fun y => g (x, y)) ∧ HasCompactSupport (fun y => g (x, y))) ∧
      IsLocallyConstant (fun x => fun y => g (x, y)) ∧
      ∀ x, x ∉ Prod.fst '' tsupport g → ∀ y, g (x, y) = 0 := by sorry
