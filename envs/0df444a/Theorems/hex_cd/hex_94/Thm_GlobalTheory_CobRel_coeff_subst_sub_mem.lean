-- Prove2me | Theorems.hex_cd.hex_94.Thm_GlobalTheory_CobRel_coeff_subst_sub_mem
-- name    : GlobalTheory.CobRel.coeff_subst_sub_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:30.395488+00:00
-- url     : https://prove2.me/theorems/cd94124c-2b5a-5122-96bd-db443f729e85
-- title:
--   Cob Rel: coeff subst sub mem
-- statement:
--   The Cob Rel construction uses the coeff subst sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoboundaryDegreePartCocycleModIdeal.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoboundaryDegreePartCocycleModIdeal.lean#L17-L17

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ba.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesSubstCoeffSubMemIdealStatement
import Definitions.hex_75.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFormalGroupLawEvalPointsOfDegreeLeOneStatement
import Definitions.hex_f2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowFirstAddSecondThreeGroupsStatement
import Definitions.hex_21.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowSecondAddThirdThreeGroupsStatement
import Definitions.hex_62.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSecondThirdEqZeroStatement
import Definitions.hex_4b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEvalTwoGroupsThreeGroupsEqZeroOfNeZeroStatement
import Definitions.hex_f9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryDegreePartCocycleModIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobRel

theorem GlobalTheory.CobRel.coeff_subst_sub_mem : ∀ {B Q σ τ : Type} [CommRing B] [CommRing Q] [Algebra B Q] [Fintype σ] (N : Ideal B) (u ℓ : σ → MvPowerSeries τ B), (∀ s, constantCoeff (u s) = 0) → (∀ s (β : τ →₀ ℕ), β.degree ≤ 1 → coeff β (u s) = coeff β (ℓ s)) → ∀ (m : ℕ) (c : MvPowerSeries σ Q), (∀ α : σ →₀ ℕ, α.degree < m → ∃ b ∈ N, coeff α c = algebraMap B Q b) → ∀ (w : τ →₀ ℕ), w.degree = m → ∃ r ∈ N, coeff w (subst (up Q u) c) - coeff w (subst (up Q ℓ) c) = algebraMap B Q r := by sorry
