-- Prove2me | Theorems.hex_b7.hex_e9.Thm_GroundTheory_LocalField_valuation_psEval_sub_left
-- name    : GroundTheory.LocalField.valuation_psEval_sub_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:09:06.740405+00:00
-- url     : https://prove2.me/theorems/b7e9498f-170d-51b9-9700-fea34ad4dece
-- title:
--   Local Field: valuation ps Eval sub left
-- statement:
--   The Local Field construction uses the valuation ps Eval sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorFormalGroup.lean#L67-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorFormalGroup.lean#L67-L83

import Mathlib
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Definitions.hex_50.hex_9b.Def_GroundTheory_LocalFields_ConductorFormalGroup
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
open MvPowerSeries ValuativeRel
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]

theorem GroundTheory.LocalField.valuation_psEval_sub_left (F : FormalGroup 𝒪[K]) {a b : Ω} (ha : valuation Ω a < 1)
    (hb : valuation Ω b < 1) :
    valuation Ω (psEval F.toPowerSeries ![a, b] - a) = valuation Ω b := by sorry
