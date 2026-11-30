-- Prove2me | Theorems.hex_cf.hex_48.Thm_P2M_PositivityTheory_KB_MomentRationality_Cz_Pk_chain__81e59f36013e
-- name    : P2M_PositivityTheory_KB_MomentRationality_Cz_Pk_chain__81e59f36013e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:19.824944+00:00
-- url     : https://prove2.me/theorems/cf48eb0c-48ac-538e-ae91-1cd2e8c3b171
-- title:
--   P2 M Positivity Theory KB Moment Rationality Cz Pk chain  81e59f36013e: P2 M Positivity Theory KB Moment Rationality Cz Pk chain  81e59f36013e
-- statement:
--   The P2 M Positivity Theory KB Moment Rationality Cz Pk chain  81e59f36013e construction uses the P2 M Positivity Theory KB Moment Rationality Cz Pk chain  81e59f36013e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L25-L31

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

theorem P2M_PositivityTheory_KB_MomentRationality_Cz_Pk_chain__81e59f36013e (t : ℕ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} (h : ∀ k, k + 1 ≤ n → t (k + 1) ≤ t k + τ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : t j ≤ t i + n * τ := by sorry

alias «PositivityTheory».«KB».«MomentRationality».«Cz».«Pk».«chain'» := P2M_PositivityTheory_KB_MomentRationality_Cz_Pk_chain__81e59f36013e
