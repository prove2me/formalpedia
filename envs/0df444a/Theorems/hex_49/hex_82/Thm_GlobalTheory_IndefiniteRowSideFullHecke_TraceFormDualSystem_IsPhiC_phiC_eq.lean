-- Prove2me | Theorems.hex_49.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_IsPhiC_phiC_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.IsPhiC.phiC_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:01:04.760916+00:00
-- url     : https://prove2.me/theorems/4982a1ac-bae3-5018-be58-49e3a78903e0
-- title:
--   Is Phi C: phi C eq
-- statement:
--   The Is Phi C construction uses the phi C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L162-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L162-L165

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y]
variable {E Y}
variable (E Y)
variable {E Y}
variable (E Y)
variable {E Y}
variable [Module.Finite (𝓞 E) Y] [Module.Projective (𝓞 E) Y]

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.IsPhiC.phiC_eq {β : balancedForms E Y} (hβ : IsPosSemidef β) {r : ℝ} (h : IsPhiC β r) :
    phiC β hβ = r := by sorry
