-- Prove2me | Theorems.hex_50.hex_2c.Thm_GlobalTheory_ShapeUniform_rank_at
-- name    : GlobalTheory.ShapeUniform.rank_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:52:52.509687+00:00
-- url     : https://prove2.me/theorems/502cbbb3-1dbc-5f44-8de6-2763ca74864d
-- title:
--   Shape Uniform: rank at
-- statement:
--   The Shape Uniform construction uses the rank at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThreeLeSplitAt.lean#L247-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThreeLeSplitAt.lean#L247-L291

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLeWidth
import Definitions.hex_05.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThreeLeSplitAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.ShapeUniform
variable {eps : ℝ} (Fm : FamP eps) {x : ℝ}

theorem GlobalTheory.ShapeUniform.rank_at (hx3 : 3 ≤ x) (hx1 : Fm.x1 < x) (i : Fm.Ix x) :
    2 * Real.logb 5 ((Fm.L x i).sc.a ^ 2) + 2 ≤ ((Fm.D x i).R.k : ℝ) - 1 := by sorry
