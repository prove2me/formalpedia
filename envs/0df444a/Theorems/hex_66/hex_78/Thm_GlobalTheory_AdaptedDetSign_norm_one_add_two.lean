-- Prove2me | Theorems.hex_66.hex_78.Thm_GlobalTheory_AdaptedDetSign_norm_one_add_two
-- name    : GlobalTheory.AdaptedDetSign.norm_one_add_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:52.169665+00:00
-- url     : https://prove2.me/theorems/6678a471-ea95-52e9-b339-86d9b81503f6
-- title:
--   Adapted Det Sign: norm one add two
-- statement:
--   The Adapted Det Sign construction uses the norm one add two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceW0PowFourEven.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceW0PowFourEven.lean#L60-L67

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_d4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmUnitPowFourIdempotentModEight
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicArithmetic_WeightCongruences_DvdNormSubOneOfIdempotentInterpolationRelNormOne
import Definitions.hex_a9.hex_f8.Def_Development_AutomorphicArithmetic_WeightCongruences_NormRootOfUnityQuadraticSubfield
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceW0PowFourEven
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AdaptedDet
open GlobalTheory GlobalTheory.AdaptedDetSign

theorem GlobalTheory.AdaptedDetSign.norm_one_add_two {E : Type} [Field E] [NumberField E] (u : 𝓞 E) :
    (4 : ℤ) ∣ Algebra.norm ℤ (1 + 2 * u : 𝓞 E) - (1 + 2 * Algebra.trace ℤ (𝓞 E) u) := by sorry
