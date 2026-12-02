-- Prove2me | Theorems.hex_52.hex_3d.Thm_GroundTheory_LocalField_unitsModCoset_subset
-- name    : GroundTheory.LocalField.unitsModCoset_subset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:55:52.013065+00:00
-- url     : https://prove2.me/theorems/523dba27-88c0-52aa-9c76-0a47b3597f9b
-- title:
--   Local Field: units Mod Coset subset
-- statement:
--   The Local Field construction uses the units Mod Coset subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalZetaGauss.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalZetaGauss.lean#L49-L54

import Mathlib
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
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

theorem GroundTheory.LocalField.unitsModCoset_subset {c : ℕ} (t : unitsModFiltration K c) :
    unitsModCoset t ⊆ (unitFiltrationUnits K 0 : Set Kˣ) := by sorry
