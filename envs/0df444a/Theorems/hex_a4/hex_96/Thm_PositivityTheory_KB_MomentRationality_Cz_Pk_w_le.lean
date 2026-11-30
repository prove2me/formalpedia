-- Prove2me | Theorems.hex_a4.hex_96.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_w_le
-- name    : PositivityTheory.KB.MomentRationality.Cz.Pk.w_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:32.823937+00:00
-- url     : https://prove2.me/theorems/a496fe01-2b34-5b5f-ae76-e3714ebe6370
-- title:
--   Pk: w le
-- statement:
--   The Pk construction uses the w le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L54-L63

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

theorem PositivityTheory.KB.MomentRationality.Cz.Pk.w_le (t : ℕ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) (h : ∀ k, k + 1 ≤ n → t (k + 1) ≤ t k + τ) :
    ∑ k ∈ range n, |t k - t (k + 1)| ≤ (t 0 - t n) + 2 * n * τ := by sorry
