-- Prove2me | Theorems.hex_7c.hex_99.Thm_GroundTheory_LocalField_ramificationIndex_pos
-- name    : GroundTheory.LocalField.ramificationIndex_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:18:07.19003+00:00
-- url     : https://prove2.me/theorems/7c99c2cf-8f1f-48f7-80c8-f6507641bcf8
-- title:
--   Local Field: ramification Index pos
-- statement:
--   The Local Field construction uses the ramification Index pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Integers.lean#L148-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Integers.lean#L148-L148

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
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
open ValuativeRel
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L]
variable [FiniteDimensional K L]

theorem GroundTheory.LocalField.ramificationIndex_pos : 0 < ramificationIndex K L := by sorry
