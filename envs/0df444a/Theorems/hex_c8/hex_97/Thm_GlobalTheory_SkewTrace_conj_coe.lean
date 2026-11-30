-- Prove2me | Theorems.hex_c8.hex_97.Thm_GlobalTheory_SkewTrace_conj_coe
-- name    : GlobalTheory.SkewTrace.conj_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:07:38.331639+00:00
-- url     : https://prove2.me/theorems/c897a048-a425-5610-b358-8f7e244c1178
-- title:
--   Skew Trace: conj coe
-- statement:
--   The Skew Trace construction uses the conj coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L33-L34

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

theorem GlobalTheory.SkewTrace.conj_coe (H : Host E) (a : 𝓞 E) : IsCMField.complexConj E (a : E) = ((H.bar a : 𝓞 E) : E) := by sorry
