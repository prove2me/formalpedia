-- Prove2me | Theorems.hex_7d.hex_b2.Thm_GroundTheory_LocalField_residueCard_ne_zero_complex
-- name    : GroundTheory.LocalField.residueCard_ne_zero_complex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T09:37:49.879593+00:00
-- url     : https://prove2.me/theorems/7db2aaab-0032-5904-9336-fa942495db19
-- title:
--   Local Field: residue Card ne zero complex
-- statement:
--   The Local Field construction uses the residue Card ne zero complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalZetaShell.lean#L200-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalZetaShell.lean#L200-L201

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_14.hex_8f.Def_GroundTheory_LocalFields_LocalZetaShell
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
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.LocalField.residueCard_ne_zero_complex : (residueCard K : ℂ) ≠ 0 := by sorry
