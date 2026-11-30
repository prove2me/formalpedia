-- Prove2me | Theorems.hex_ac.hex_4e.Thm_GlobalTheory_LatticePairSum_exists_matrix_of_index_ne_zero
-- name    : GlobalTheory.LatticePairSum.exists_matrix_of_index_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:06:26.771658+00:00
-- url     : https://prove2.me/theorems/ac4e2541-602c-4b2f-9ee9-1abe87cd705a
-- title:
--   Lattice Pair Sum: exists matrix of index ne zero
-- statement:
--   The Lattice Pair Sum construction uses the exists matrix of index ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L43-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L43-L78

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.LatticePairSum
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)]

theorem GlobalTheory.LatticePairSum.exists_matrix_of_index_ne_zero {r : ℕ} (M : Submodule O (Fin r → O))
    (hM : M.toAddSubgroup.index ≠ 0) :
    ∃ B : Matrix (Fin r) (Fin r) O, B.det ≠ 0 ∧ LinearMap.range B.mulVecLin = M := by sorry
