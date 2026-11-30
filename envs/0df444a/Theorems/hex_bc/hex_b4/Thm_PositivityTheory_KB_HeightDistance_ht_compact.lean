-- Prove2me | Theorems.hex_bc.hex_b4.Thm_PositivityTheory_KB_HeightDistance_ht_compact
-- name    : PositivityTheory.KB.HeightDistance.ht_compact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:12:26.254152+00:00
-- url     : https://prove2.me/theorems/bcb498a3-95c8-4927-ab0d-9dc4432ad745
-- title:
--   Height Distance: ht compact
-- statement:
--   The Height Distance construction uses the ht compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeightContinuity/ContinuousHt.lean#L272-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeightContinuity/ContinuousHt.lean#L272-L277

import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Definitions.hex_c3.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_ContinuousHt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.HeightDistance.ht_compact [IsTotallyComplex L] (hN : 1 ≤ N) (K : Set (Gp L N)) (hK : IsCompact K) :
    ∃ C, ∀ g ∈ K, ∀ x, ht (x * g) ≤ C * ht x := by sorry
