-- Prove2me | Theorems.hex_d2.hex_60.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_exists_finite_representatives_A_mod_pow_l_pow_X
-- name    : PositivityTheory.CompleteLocalMinorRing.Minor.exists_finite_representatives_A_mod_pow_l_pow_X
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:14.08326+00:00
-- url     : https://prove2.me/theorems/d260c2ce-b084-5a55-b21f-d795e7e29603
-- title:
--   Minor: exists finite representatives A mod pow l pow X
-- statement:
--   The Minor construction uses the exists finite representatives A mod pow l pow X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L131-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L131-L162

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.CompleteLocalMinorRing PositivityTheory.CompleteLocalMinorRing.Minor
open PowerSeries GlobalTheory.BK Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
variable (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
variable (O K)

theorem PositivityTheory.CompleteLocalMinorRing.Minor.exists_finite_representatives_A_mod_pow_l_pow_X [FiniteDimensional ℚ_[l] K] (n m : ℕ) :
    ∃ T : Set K⟦X⟧, T.Finite ∧ (∀ t ∈ T, t ∈ A O K) ∧ ∀ f ∈ A O K, ∃ t ∈ T, ∃ g ∈ A O K,
      ∃ h ∈ A O K, f = t + (l : K⟦X⟧) ^ n * g + X ^ m * h := by sorry
