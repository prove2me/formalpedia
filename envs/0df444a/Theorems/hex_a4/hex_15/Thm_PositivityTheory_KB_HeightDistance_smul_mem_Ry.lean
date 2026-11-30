-- Prove2me | Theorems.hex_a4.hex_15.Thm_PositivityTheory_KB_HeightDistance_smul_mem_Ry
-- name    : PositivityTheory.KB.HeightDistance.smul_mem_Ry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:10:07.357887+00:00
-- url     : https://prove2.me/theorems/a415e7b8-95f7-5827-8259-52904ef38d6a
-- title:
--   Height Distance: smul mem Ry
-- statement:
--   The Height Distance construction uses the smul mem Ry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeightContinuity/ContinuousHt.lean#L140-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeightContinuity/ContinuousHt.lean#L140-L143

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

theorem PositivityTheory.KB.HeightDistance.smul_mem_Ry (B : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ) (hpos : 0 < lm B) :
    (lm B)⁻¹ • hB B ∈ Ry L N := by sorry
