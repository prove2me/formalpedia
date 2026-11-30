-- Prove2me | Theorems.hex_69.hex_ed.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_phi_ge
-- name    : PositivityTheory.KB.MomentRationality.Cz.Pk.phi_ge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:58:53.39848+00:00
-- url     : https://prove2.me/theorems/69ed7925-a74e-5e7f-9bb7-e09f24cc5b99
-- title:
--   Pk: phi ge
-- statement:
--   The Pk construction uses the phi ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L33-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L33-L52

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_44.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_AbsLeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Finset
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}

theorem PositivityTheory.KB.MomentRationality.Cz.Pk.phi_ge (t : ℕ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : ∀ n : ℕ, (∀ k, k + 1 ≤ n → t (k + 1) ≤ t k + τ) →
    (n : ℝ) * (t 0 - t n) - (n : ℝ) ^ 3 * τ ≤ ∑ j ∈ range (n + 1), ∑ i ∈ range j, (t i - t j) := by sorry
