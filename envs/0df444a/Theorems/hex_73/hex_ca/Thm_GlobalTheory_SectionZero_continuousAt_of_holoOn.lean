-- Prove2me | Theorems.hex_73.hex_ca.Thm_GlobalTheory_SectionZero_continuousAt_of_holoOn
-- name    : GlobalTheory.SectionZero.continuousAt_of_holoOn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:05:42.274852+00:00
-- url     : https://prove2.me/theorems/73ca1722-4b54-4838-9c18-6e480e65d589
-- title:
--   Section Zero: continuous At of holo On
-- statement:
--   The Section Zero construction uses the continuous At of holo On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryComplementOpenDense.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryComplementOpenDense.lean#L17-L28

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

theorem GlobalTheory.SectionZero.continuousAt_of_holoOn (A : FinHolAtlas D Y) {U : Set Y} {f : Y → ℂ}
    (hf : A.HoloOn U f) {y₀ : Y} (hy₀ : y₀ ∈ U) : ContinuousAt f y₀ := by sorry
