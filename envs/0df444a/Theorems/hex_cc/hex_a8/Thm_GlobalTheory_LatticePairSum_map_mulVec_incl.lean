-- Prove2me | Theorems.hex_cc.hex_a8.Thm_GlobalTheory_LatticePairSum_map_mulVec_incl
-- name    : GlobalTheory.LatticePairSum.map_mulVec_incl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:05:33.98775+00:00
-- url     : https://prove2.me/theorems/cca8eb89-6ed9-45a4-af0e-0f6d5110a902
-- title:
--   Lattice Pair Sum: map mul Vec incl
-- statement:
--   The Lattice Pair Sum construction uses the map mul Vec incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L132-L136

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
variable (O K : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}
variable {O K}

theorem GlobalTheory.LatticePairSum.map_mulVec_incl (A : Matrix (Fin r) (Fin r) O) (x : Fin r → O) :
    (A.map (algebraMap O K)).mulVec (incl O K r x) = incl O K r (A.mulVec x) := by sorry
