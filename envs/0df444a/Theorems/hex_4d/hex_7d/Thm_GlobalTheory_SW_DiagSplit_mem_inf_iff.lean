-- Prove2me | Theorems.hex_4d.hex_7d.Thm_GlobalTheory_SW_DiagSplit_mem_inf_iff
-- name    : GlobalTheory.SW.DiagSplit.mem_inf_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:44:40.812223+00:00
-- url     : https://prove2.me/theorems/4d7d13eb-436b-5435-9563-f81da6186367
-- title:
--   Diag Split: mem inf iff
-- statement:
--   The Diag Split construction uses the mem inf iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledLatticeSplit.lean#L185-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledLatticeSplit.lean#L185-L194

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DiagSplit
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
variable [IsCMField E]
variable (X : Data E r)
variable {X}

theorem GlobalTheory.SW.DiagSplit.mem_inf_iff {L₁ L₂ : Lt E r} (h₁ : SelfD X L₁) (h₂ : SelfD X L₂) (x : Fin r → E) :
    (x ∈ L₁ ∧ x ∈ L₂) ↔ ∀ y ∈ L₁ ⊔ L₂, pair (x ᵥ* skew X) y ∈ intTr E := by sorry
