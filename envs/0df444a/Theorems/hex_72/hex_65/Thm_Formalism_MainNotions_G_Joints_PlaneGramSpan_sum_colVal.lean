-- Prove2me | Theorems.hex_72.hex_65.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_sum_colVal
-- name    : Formalism.MainNotions.G.Joints.PlaneGramSpan.sum_colVal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:50.7135+00:00
-- url     : https://prove2.me/theorems/726544a3-3021-5ac4-8153-54738ca15b4e
-- title:
--   Plane Gram Span: sum col Val
-- statement:
--   The Plane Gram Span construction uses the sum col Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L260-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L260-L272

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.PlaneGramSpan.sum_colVal (T x : ℤ) (h1 : -T ≤ x) (h2 : x ≤ T) :
    ∑ c ∈ Finset.Icc (-T) T, ((if 1 ≤ c ∧ c ≤ x then (1 : ℤ) else 0) - (if c ≤ 0 ∧ x < c then (1 : ℤ) else 0)) = x := by sorry
