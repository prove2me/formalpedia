-- Prove2me | Theorems.hex_7e.hex_a2.Thm_GlobalTheory_LatticeIndex_index_range_matrix
-- name    : GlobalTheory.LatticeIndex.index_range_matrix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:59:56.870219+00:00
-- url     : https://prove2.me/theorems/7ea21d58-f6d7-554c-9be6-ef3d35cf1cc2
-- title:
--   Lattice Index: index range matrix
-- statement:
--   The Lattice Index construction uses the index range matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L28-L49

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.LatticeIndex.index_range_matrix (m : Matrix (Fin n) (Fin n) (𝓞 E)) (hm : m.det ≠ 0) :
    (LinearMap.range m.mulVecLin).toAddSubgroup.index = (Algebra.norm ℤ m.det).natAbs := by sorry
