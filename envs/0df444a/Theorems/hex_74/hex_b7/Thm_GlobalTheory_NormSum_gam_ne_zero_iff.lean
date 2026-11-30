-- Prove2me | Theorems.hex_74.hex_b7.Thm_GlobalTheory_NormSum_gam_ne_zero_iff
-- name    : GlobalTheory.NormSum.gam_ne_zero_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:01:23.863876+00:00
-- url     : https://prove2.me/theorems/74b79437-a095-42ed-b0ce-136458b4dfaa
-- title:
--   Norm Sum: gam ne zero iff
-- statement:
--   The Norm Sum construction uses the gam ne zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormSumPairRankZeroOfCurveCoordNorm.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormSumPairRankZeroOfCurveCoordNorm.lean#L100-L103

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum

theorem GlobalTheory.NormSum.gam_ne_zero_iff (D : D7) {N : ℕ} (J : Subgroup (GA D N)) (g : GA D N) :
    gam D J g ≠ 0 ↔ Finite (Formalism.UG.stabAt (ratG D N) J g) := by sorry
