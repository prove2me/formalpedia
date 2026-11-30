-- Prove2me | Theorems.hex_6f.hex_2f.Thm_PositivityTheory_KB_SpectralGap_DesignMultiplication_bridge
-- name    : PositivityTheory.KB.SpectralGap.DesignMultiplication.bridge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:59:36.700229+00:00
-- url     : https://prove2.me/theorems/6f2f9ef7-beba-5926-8f65-4627ef702dff
-- title:
--   Design Multiplication: bridge
-- statement:
--   The Design Multiplication construction uses the bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDesign.lean#L158-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDesign.lean#L158-L230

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

theorem PositivityTheory.KB.SpectralGap.DesignMultiplication.bridge {Γ : Type*} [Group Γ] (H N : Subgroup Γ) [N.Normal] (hNH : N ≤ H) (hH : H.index ≠ 0)
    [Fintype (Γ ⧸ N)] (φ : Γ → ℝ) (hφ : ∀ h ∈ H, ∀ k, φ (h * k) = φ k) :
    (H.index : ℝ)⁻¹ * ∑ᶠ c : Quotient (QuotientGroup.rightRel H), φ c.out =
      (Fintype.card (Γ ⧸ N) : ℝ)⁻¹ * ∑ q : Γ ⧸ N, φ q.out := by sorry
