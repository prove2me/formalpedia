-- Prove2me | Theorems.hex_bb.hex_07.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSL_jnt_slope_low
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JSL.jnt_slope_low
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:01:49.85091+00:00
-- url     : https://prove2.me/theorems/bb073f2b-3020-59d0-9186-d3dd2edebcea
-- title:
--   JSL: jnt slope low
-- statement:
--   The JSL construction uses the jnt slope low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1413-L1470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1413-L1470

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JSL
open Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.GlobalTheoryTheory.JSL.jnt_slope_low (nT a La k f m lT lk B Sc Lx C5 Cp cL Cc S1 : ℝ)
    (hnT : 0 ≤ nT) (ha : 0 ≤ a) (hLa0 : 0 ≤ La) (hk0 : 0 < k) (hf0 : 0 ≤ f) (hm0 : 0 ≤ m) (hmk : m ≤ k)
    (hlT0 : 0 ≤ lT) (hlTLa : lT ≤ Cc * m * La) (hlk0 : 0 ≤ lk) (hlk : lk ≤ 5 * La)
    (hB0 : 0 ≤ B) (hSc0 : 0 ≤ Sc) (hScB : Sc ≤ B) (hLx0 : 0 ≤ Lx) (hLxLa : Lx ≤ La)
    (hC5 : C5 ≤ Cp) (hCp : 0 ≤ Cp) (hcL : 0 ≤ cL) (hCc : 0 ≤ Cc)
    (hfkB : f * k * B ≤ nT * a) (hfk2 : f * k ^ 2 ≤ nT * a) (hS1 : S1 ≤ nT * (2 * a / k * lT)) :
    -((2 * Cc + Cp * (12 + Cc + cL)) * nT * a * La * (1 + m / k)) ≤
      -S1 - C5 * nT * a * lk - C5 * f * k * B * lk - C5 * f * Sc * lT - C5 * f * k ^ 2 * (cL * Lx) := by sorry
