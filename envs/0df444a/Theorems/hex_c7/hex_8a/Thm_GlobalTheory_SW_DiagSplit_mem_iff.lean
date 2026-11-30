-- Prove2me | Theorems.hex_c7.hex_8a.Thm_GlobalTheory_SW_DiagSplit_mem_iff
-- name    : GlobalTheory.SW.DiagSplit.mem_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:24:22.530056+00:00
-- url     : https://prove2.me/theorems/c78a6084-35f0-5305-8b0b-4ef03e0e4011
-- title:
--   Diag Split: mem iff
-- statement:
--   The Diag Split construction uses the mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledLatticeSplit.lean#L180-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledLatticeSplit.lean#L180-L183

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

theorem GlobalTheory.SW.DiagSplit.mem_iff {L : Lt E r} (hL : SelfD X L) (x : Fin r → E) :
    x ∈ L ↔ ∀ y ∈ L, pair (x ᵥ* skew X) y ∈ intTr E := by sorry
