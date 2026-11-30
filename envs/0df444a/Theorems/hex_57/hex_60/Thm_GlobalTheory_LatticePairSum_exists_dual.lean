-- Prove2me | Theorems.hex_57.hex_60.Thm_GlobalTheory_LatticePairSum_exists_dual
-- name    : GlobalTheory.LatticePairSum.exists_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:05:43.386791+00:00
-- url     : https://prove2.me/theorems/5760dd50-2101-54ce-ad21-ad79540ed1d7
-- title:
--   Lattice Pair Sum: exists dual
-- statement:
--   The Lattice Pair Sum construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L189-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L189-L253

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
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
omit [IsDiscreteValuationRing O]

theorem GlobalTheory.LatticePairSum.exists_dual (B : Matrix (Fin r) (Fin r) O) (hB : B.det ≠ 0) (g : GL (Fin r) K)
    (h : (lat O K (g : Matrix (Fin r) (Fin r) K)).comap (incl O K r) =
      LinearMap.range B.mulVecLin) :
    ∃ A : Matrix (Fin r) (Fin r) O,
      A.map (algebraMap O K) =
        ((g⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) * B.map (algebraMap O K) ∧
      A.det ≠ 0 ∧
      (stdLat O K r).toAddSubgroup.relIndex
          (lat O K (g : Matrix (Fin r) (Fin r) K)).toAddSubgroup =
        (LinearMap.range A.mulVecLin).toAddSubgroup.index := by sorry
