-- Prove2me | Theorems.hex_85.hex_f4.Thm_GlobalTheory_RealTheta_fi_sub_mem
-- name    : GlobalTheory.RealTheta.fi_sub_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:12:56.660034+00:00
-- url     : https://prove2.me/theorems/85f485d2-22ab-5939-be62-b94b48cc4b04
-- title:
--   Real Theta: fi sub mem
-- statement:
--   The Real Theta construction uses the fi sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantTraceGeneratorLocal.lean#L123-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantTraceGeneratorLocal.lean#L123-L124

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_e1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantTraceGeneratorLocal
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.RealTheta.fi_sub_mem (N : FractionalIdeal (𝓞 E)⁰ E) {x y : E} (hx : x ∈ N) (hy : y ∈ N) : x - y ∈ N := by sorry
