-- Prove2me | Theorems.hex_bf.hex_88.Thm_GlobalTheory_AlgCutSubgroup_inv_sub_one
-- name    : GlobalTheory.AlgCutSubgroup.inv_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:23:29.586354+00:00
-- url     : https://prove2.me/theorems/bf889017-2c5a-50ba-b9a0-96f8d7ea4374
-- title:
--   Alg Cut Subgroup: inv sub one
-- statement:
--   The Alg Cut Subgroup construction uses the inv sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralPointsAlgebraSubgroup.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralPointsAlgebraSubgroup.lean#L18-L31

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPointsCountableDiscreteSubgroupAdelic
import Definitions.hex_3f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralPointsAlgebraSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.AlgCutSubgroup
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.AlgCutSubgroup.inv_sub_one (g : Formalism.REAL.UJ ε) :
    uMat g⁻¹ - 1 = Formalism.REAL.Jm ε * (uMat g - 1)ᴴ * Formalism.REAL.Jm ε := by sorry
