-- Prove2me | Theorems.hex_8e.hex_e8.Thm_Formalism_MainNotions_AuxBlock8_Pf_DI_arith
-- name    : Formalism.MainNotions.AuxBlock8.Pf.DI_arith
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:45:35.790008+00:00
-- url     : https://prove2.me/theorems/8ee81df7-eee7-5342-9cef-2f558e9967c7
-- title:
--   Pf: DI arith
-- statement:
--   The Pf construction uses the DI arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L360-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L360-L378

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

theorem Formalism.MainNotions.AuxBlock8.Pf.DI_arith (x DI Np Y2 N1 k lb : ℝ) (hx : 1 ≤ x) (hDI0 : 0 ≤ DI) (hNp0 : 0 ≤ Np) (hN10 : 0 ≤ N1) (hk0 : 0 ≤ k)
    (hlb0 : 0 ≤ lb) (hDI : 320 * DI + 1 ≤ x) (hNp : Np ≤ 40 * x ^ 3) (hY2 : Y2 = x ^ 26) (hN1 : N1 ≤ x) (hk : k ≤ x ^ 6)
    (hlb : lb ≤ 4 * x) : DI * Np * Y2 * (N1 ^ 5 + k ^ 3) * lb + 1 ≤ x ^ 49 := by sorry
