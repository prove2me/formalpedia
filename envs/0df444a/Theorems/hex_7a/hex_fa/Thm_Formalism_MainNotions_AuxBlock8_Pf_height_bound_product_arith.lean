-- Prove2me | Theorems.hex_7a.hex_fa.Thm_Formalism_MainNotions_AuxBlock8_Pf_height_bound_product_arith
-- name    : Formalism.MainNotions.AuxBlock8.Pf.height_bound_product_arith
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:25.54613+00:00
-- url     : https://prove2.me/theorems/7afaae02-c54d-55f1-b05b-bf01920e40e5
-- title:
--   Pf: height bound product arith
-- statement:
--   The Pf construction uses the height bound product arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L380-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L380-L408

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf

theorem Formalism.MainNotions.AuxBlock8.Pf.height_bound_product_arith (x kI k N n' Q4 DI c Y E1 E2 b' : ℝ) (hx : 7 ≤ x) (hkI0 : 0 ≤ kI) (hk0 : 0 ≤ k) (hN0 : 0 ≤ N)
    (hn0 : 0 ≤ n') (hQ0 : 0 ≤ Q4) (hDI0 : 0 ≤ DI) (hc0 : 0 ≤ c) (hE1 : 1 ≤ E1) (hkI : kI ≤ x) (hk : k ≤ x ^ 6)
    (hN : N ≤ x ^ 3) (hn : n' ≤ x ^ 3) (hQ : Q4 ≤ E2) (hDI : DI ≤ x ^ 49) (hc : c ≤ 16 * x ^ 6 * E1) (hY : Y = x ^ 13)
    (hb : x ^ 86 * (E2 * E1) ≤ b') :
    kI * k ^ 3 * N * Q4 * (8 * (DI + 1) + N * c + n' * c) * Y ≤ b' := by sorry
