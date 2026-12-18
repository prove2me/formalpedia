-- Prove2me | Theorems.hex_a2.hex_96.Thm_GlobalTheory_RealTheta_exists_sub_bar_notMem
-- name    : GlobalTheory.RealTheta.exists_sub_bar_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:09:50.394957+00:00
-- url     : https://prove2.me/theorems/a29697f1-d4c7-53aa-a7cf-27b41cfcdf53
-- title:
--   Real Theta: exists sub bar not Mem
-- statement:
--   The Real Theta construction uses the exists sub bar not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantTraceGeneratorLocal.lean#L47-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantTraceGeneratorLocal.lean#L47-L62

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_e1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantTraceGeneratorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.RealTheta
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.RealTheta.exists_sub_bar_notMem (H : Host E) {𝔭 : Ideal (𝓞 E)} (h𝔭 : 𝔭 ≠ ⊤) : ∃ c, c - H.bar c ∉ 𝔭 := by sorry
