-- Prove2me | Theorems.hex_a1.hex_ec.Thm_GlobalTheory_BK_isUnit_one_sub_mul_l
-- name    : GlobalTheory.BK.isUnit_one_sub_mul_l
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:40.243919+00:00
-- url     : https://prove2.me/theorems/a1ec70b9-af3d-471c-bf24-b0db9a12d364
-- title:
--   BK: is Unit one sub mul l
-- statement:
--   The BK construction uses the is Unit one sub mul l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowSmulMemRangeOfFiniteLengthCoker.lean#L37-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowSmulMemRangeOfFiniteLengthCoker.lean#L37-L66

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowSmulMemRangeOfFiniteLengthCoker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]

theorem GlobalTheory.BK.isUnit_one_sub_mul_l (b : A O K) : IsUnit (1 - b * (l : A O K)) := by sorry
