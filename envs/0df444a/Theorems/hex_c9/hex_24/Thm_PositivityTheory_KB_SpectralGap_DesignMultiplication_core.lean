-- Prove2me | Theorems.hex_c9.hex_24.Thm_PositivityTheory_KB_SpectralGap_DesignMultiplication_core
-- name    : PositivityTheory.KB.SpectralGap.DesignMultiplication.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:59:34.043696+00:00
-- url     : https://prove2.me/theorems/c9245df5-2ae3-52e0-bcf5-27451f53c411
-- title:
--   Design Multiplication: core
-- statement:
--   The Design Multiplication construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDesign.lean#L25-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDesign.lean#L25-L125

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_5d.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDesign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.DesignMultiplication
open Finset

theorem PositivityTheory.KB.SpectralGap.DesignMultiplication.core {G : Type*} [Group G] [Fintype G] (E E' : Subgroup G)
    (htt : ∀ g, g ∉ E → ∀ g', g' ∉ E → ∃ e ∈ E, ∃ e' ∈ E, g' = e * g * e')
    (f g : G → ℝ) (hf : ∀ e ∈ E, ∀ k, f (e * k) = f k) (hg : ∀ e ∈ E', ∀ k, g (e * k) = g k)
    (h0 : ∑ k, f k = 0) :
    (∑ k, f k * g k) ^ 2 * ((E.subgroupOf E').index : ℝ) ≤ (∑ k, f k ^ 2) * ∑ k, g k ^ 2 := by sorry
