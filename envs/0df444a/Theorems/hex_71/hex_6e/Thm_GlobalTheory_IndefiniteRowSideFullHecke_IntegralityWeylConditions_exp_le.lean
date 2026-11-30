-- Prove2me | Theorems.hex_71.hex_6e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralityWeylConditions_exp_le
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions.exp_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:34.150068+00:00
-- url     : https://prove2.me/theorems/716ef4d5-a6c6-5ba6-b5bb-7b20bf972ef1
-- title:
--   Integrality Weyl Conditions: exp le
-- statement:
--   The Integrality Weyl Conditions construction uses the exp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/KernelAwayPrimes.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/KernelAwayPrimes.lean#L126-L133

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_2d.hex_1f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_KernelAwayPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions.exp_le (D : D7) (i : ℕ) (hi : i < D.R.m) :
    D.R.f * D.R.N i * D.R.N (i + 1) ≤ D.R.f * D.R.N D.R.m * (D.R.N D.R.m + D.R.t) := by sorry
