-- Prove2me | Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
-- name    : GroundTheory.LocalField.herbrandPhiOrderIso_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T08:38:52.60239+00:00
-- url     : https://prove2.me/theorems/6ec4f27e-24e4-595e-9e92-26813c4ffd06
-- title:
--   Local Field: herbrand Phi Order Iso apply
-- statement:
--   The Local Field construction uses the herbrand Phi Order Iso apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/HerbrandFunction.lean#L302-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/HerbrandFunction.lean#L302-L303

import Mathlib
import Definitions.hex_0f.hex_cb.Def_GroundTheory_LocalFields_LowerIndex
import Definitions.hex_da.hex_e7.Def_GroundTheory_LocalFields_HerbrandFunction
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
open GroundTheory GroundTheory.LocalField
open ValuativeRel Filter Topology MeasureTheory
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable {K L}

theorem GroundTheory.LocalField.herbrandPhiOrderIso_apply (u : ℝ) : herbrandPhiOrderIso K L u = herbrandPhi K L u := by sorry

attribute [defeq] GroundTheory.LocalField.herbrandPhiOrderIso_apply
