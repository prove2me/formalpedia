-- Prove2me | Theorems.hex_da.hex_9d.Thm_GlobalTheory_SkewTrace_Jd_not_le
-- name    : GlobalTheory.SkewTrace.Jd_not_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:58:58.610124+00:00
-- url     : https://prove2.me/theorems/da9d0c5e-3060-525e-abeb-318f0365a331
-- title:
--   Skew Trace: Jd not le
-- statement:
--   The Skew Trace construction uses the Jd not le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L71-L78

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
import Definitions.hex_70.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SkewTrace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
local notation "cj" => IsCMField.complexConj E

theorem GlobalTheory.SkewTrace.Jd_not_le {P : Ideal (𝓞 E)} (hP : P ≠ ⊤) : ¬ Jd E ≤ (P : FractionalIdeal (𝓞 E)⁰ E) * Jd E := by sorry
