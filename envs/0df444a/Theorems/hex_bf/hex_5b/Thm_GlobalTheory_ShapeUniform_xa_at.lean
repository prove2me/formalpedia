-- Prove2me | Theorems.hex_bf.hex_5b.Thm_GlobalTheory_ShapeUniform_xa_at
-- name    : GlobalTheory.ShapeUniform.xa_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:52:56.0527+00:00
-- url     : https://prove2.me/theorems/bf5beb08-b5a2-5ecc-baf8-7cb74dd9407a
-- title:
--   Shape Uniform: xa at
-- statement:
--   The Shape Uniform construction uses the xa at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThreeLeSplitAt.lean#L293-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThreeLeSplitAt.lean#L293-L301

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

theorem GlobalTheory.ShapeUniform.xa_at (hx1 : Fm.x1 < x) (i : Fm.Ix x) (hg : Big eps x) :
    (Fm.L x i).sc.X'' (Fm.D x i).R.n ≤ (Fm.L x i).sc.a := by sorry
