-- Prove2me | Theorems.hex_86.hex_1f.Thm_GlobalTheory_CM_CyclotomicTwentyEight_conj_cyclotomicTwentyEight_eq_neg_pow_thirteen
-- name    : GlobalTheory.CM.CyclotomicTwentyEight.conj_cyclotomicTwentyEight_eq_neg_pow_thirteen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:25:46.774793+00:00
-- url     : https://prove2.me/theorems/861fa93b-21b0-4dcf-b806-e233d9544908
-- title:
--   Cyclotomic Twenty Eight: conj cyclotomic Twenty Eight eq neg pow thirteen
-- statement:
--   The Cyclotomic Twenty Eight construction uses the conj cyclotomic Twenty Eight eq neg pow thirteen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/IsCyclotomicExtensionCyclotomicField28.lean#L131-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/IsCyclotomicExtensionCyclotomicField28.lean#L131-L149

import Mathlib
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM
open GlobalTheory.CM.CyclotomicTwentyEight

theorem GlobalTheory.CM.CyclotomicTwentyEight.conj_cyclotomicTwentyEight_eq_neg_pow_thirteen : IsCMField.ringOfIntegersComplexConj CyclotomicFieldTwentyEight z = -z ^ 13 := by sorry
