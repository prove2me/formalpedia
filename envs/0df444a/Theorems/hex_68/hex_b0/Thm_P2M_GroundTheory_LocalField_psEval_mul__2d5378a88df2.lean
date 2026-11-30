-- Prove2me | Theorems.hex_68.hex_b0.Thm_P2M_GroundTheory_LocalField_psEval_mul__2d5378a88df2
-- name    : P2M_GroundTheory_LocalField_psEval_mul__2d5378a88df2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:01:41.519207+00:00
-- url     : https://prove2.me/theorems/68b02a84-f4bd-5f8e-9c44-a0e0ad717980
-- title:
--   P2 M Ground Theory Local Field ps Eval mul  2d5378a88df2: P2 M Ground Theory Local Field ps Eval mul  2d5378a88df2
-- statement:
--   The P2 M Ground Theory Local Field ps Eval mul  2d5378a88df2 construction uses the P2 M Ground Theory Local Field ps Eval mul  2d5378a88df2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/Descent.lean#L32-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/Descent.lean#L32-L58

import Mathlib
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_96.hex_ae.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_DescentPowerSubgroups
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open scoped Topology
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]

theorem P2M_GroundTheory_LocalField_psEval_mul__2d5378a88df2 {σ : Type*} [Finite σ] (F G : MvPowerSeries σ 𝒪[K]) (x : σ → Ω)
    (hx : ∀ i, valuation Ω (x i) < 1) :
    psEval (F * G) x = psEval F x * psEval G x := by sorry

alias «GroundTheory».«LocalField».«psEval_mul'» := P2M_GroundTheory_LocalField_psEval_mul__2d5378a88df2
