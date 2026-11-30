-- Prove2me | Theorems.hex_ba.hex_f2.Thm_GlobalTheory_SectionZero_ne_zero_iff
-- name    : GlobalTheory.SectionZero.ne_zero_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:05:22.11669+00:00
-- url     : https://prove2.me/theorems/baf2444f-3304-4564-b766-b9aa3d83846c
-- title:
--   Section Zero: ne zero iff
-- statement:
--   The Section Zero construction uses the ne zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryComplementOpenDense.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryComplementOpenDense.lean#L30-L37

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.AnForm.M
noncomputable section
open GlobalTheory GlobalTheory.SectionZero
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.SectionZero.ne_zero_iff (A : FinHolAtlas D Y) {L : LocPot Y} {s : Y → Y → ℂ} (hs : IsSection A L s)
    {y₀ y : Y} (hy : y ∈ L.U y₀) : s y y ≠ 0 ↔ s y₀ y ≠ 0 := by sorry
