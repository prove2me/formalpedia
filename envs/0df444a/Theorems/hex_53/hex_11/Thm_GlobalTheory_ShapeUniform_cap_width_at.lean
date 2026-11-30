-- Prove2me | Theorems.hex_53.hex_11.Thm_GlobalTheory_ShapeUniform_cap_width_at
-- name    : GlobalTheory.ShapeUniform.cap_width_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:52:54.751861+00:00
-- url     : https://prove2.me/theorems/5311a95a-892a-5b06-92ab-7bf5576b21ba
-- title:
--   Shape Uniform: cap width at
-- statement:
--   The Shape Uniform construction uses the cap width at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThreeLeSplitAt.lean#L303-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThreeLeSplitAt.lean#L303-L324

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

theorem GlobalTheory.ShapeUniform.cap_width_at (hx1 : Fm.x1 < x) (i : Fm.Ix x) (hg : Big eps x) : ∀ (u : (Fm.D x i).what₂.Word), ∀ j < (Fm.D x i).R.m, ∀ (z : Bool × HH (Fm.D x i)), (if IsTopPl (Fm.D x i) z then (((nuD (Fm.D x i) u j z).rowLen 1 : ℕ) : ℝ) else (((nuD (Fm.D x i) u j z).rowLen 0 : ℕ) : ℝ)) ≤ (Fm.L x i).sc.b + (Fm.L x i).etaSz + 1 + 3 * (Fm.L x i).Sc := by sorry
