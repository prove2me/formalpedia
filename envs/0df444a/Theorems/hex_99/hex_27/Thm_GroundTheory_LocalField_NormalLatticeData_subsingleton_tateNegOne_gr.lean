-- Prove2me | Theorems.hex_99.hex_27.Thm_GroundTheory_LocalField_NormalLatticeData_subsingleton_tateNegOne_gr
-- name    : GroundTheory.LocalField.NormalLatticeData.subsingleton_tateNegOne_gr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T01:13:52.980019+00:00
-- url     : https://prove2.me/theorems/9927c6d1-4ca9-4d4f-90ee-db26bc54a93d
-- title:
--   Normal Lattice Data: subsingleton tate Neg One gr
-- statement:
--   The Normal Lattice Data construction uses the subsingleton tate Neg One gr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/CompleteTrivialLocal.lean#L361-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/CompleteTrivialLocal.lean#L361-L416

import Mathlib
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
import Definitions.hex_58.hex_60.Def_GroundTheory_LocalFields_NormalLattice
import Definitions.hex_00.hex_56.Def_GroundTheory_LocalFields_CompleteTrivialLocal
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
open ValuativeRel Finset
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
open GroundTheory.LocalField.NormalLatticeData
variable (D : NormalLatticeData K L)
attribute [local instance] action

theorem GroundTheory.LocalField.NormalLatticeData.subsingleton_tateNegOne_gr (j : ℕ) : Subsingleton (TateNegOne Gal(L/K) (D.filt.gr j)) := by sorry
