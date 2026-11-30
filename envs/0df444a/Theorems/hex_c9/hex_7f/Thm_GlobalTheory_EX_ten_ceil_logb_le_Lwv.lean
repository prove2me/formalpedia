-- Prove2me | Theorems.hex_c9.hex_7f.Thm_GlobalTheory_EX_ten_ceil_logb_le_Lwv
-- name    : GlobalTheory.EX.ten_ceil_logb_le_Lwv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:57:24.588397+00:00
-- url     : https://prove2.me/theorems/c97f5a49-f959-5ba7-9058-0c5ab5274845
-- title:
--   EX: ten ceil logb le Lwv
-- statement:
--   The EX construction uses the ten ceil logb le Lwv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WindowsOfExplicitParameters.lean#L78-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WindowsOfExplicitParameters.lean#L78-L97

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparisonStatement
import Definitions.hex_d4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScaleStatement
import Definitions.hex_48.hex_f6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_HostTorsionOrderLe
import Definitions.hex_62.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowsOfExplicitParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.ten_ceil_logb_le_Lwv (s : Scale) (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ s.x ^ (405 : ℝ)) :
    10 * ⌈Real.logb 5 y⌉₊ + 20 ≤ Lwv s := by sorry
