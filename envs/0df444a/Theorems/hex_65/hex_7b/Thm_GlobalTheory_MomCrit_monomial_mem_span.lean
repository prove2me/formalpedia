-- Prove2me | Theorems.hex_65.hex_7b.Thm_GlobalTheory_MomCrit_monomial_mem_span
-- name    : GlobalTheory.MomCrit.monomial_mem_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:56:15.748811+00:00
-- url     : https://prove2.me/theorems/657b534e-da64-4b50-b4d9-c77dc9199da5
-- title:
--   Mom Crit: monomial mem span
-- statement:
--   The Mom Crit construction uses the monomial mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L166-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L166-L187

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.MomCrit.monomial_mem_span {κ : Type} [Fintype κ] (m : κ →₀ ℕ) :
    MvPolynomial.monomial m (1 : ℂ) ∈ Submodule.span ℂ (Set.range (Bp (κ := κ))) := by sorry
