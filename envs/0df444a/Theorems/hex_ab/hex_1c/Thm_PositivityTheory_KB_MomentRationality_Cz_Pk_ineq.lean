-- Prove2me | Theorems.hex_ab.hex_1c.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_ineq
-- name    : PositivityTheory.KB.MomentRationality.Cz.Pk.ineq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:58:50.309075+00:00
-- url     : https://prove2.me/theorems/ab1c98bd-cb2e-5f81-b8d9-a7aa2116253b
-- title:
--   Pk: ineq
-- statement:
--   The Pk construction uses the ineq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L144-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L144-L198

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

theorem PositivityTheory.KB.MomentRationality.Cz.Pk.ineq (hN : 2 ≤ N) (T B : ℝ) (hB : B < 2 * ((N : ℝ) - 1)) : ∃ c ε : ℝ, 0 < ε ∧
    ∀ s : Fin N → ℝ, ∑ i, s i = 0 → Cone T s → B * W s - 2 * Phi s ≤ c - ε * ∑ i, |s i| := by sorry
