-- Prove2me | Theorems.hex_6a.hex_ac.Thm_GlobalTheory_T_continuous_cyclotomic_character_localGalois
-- name    : GlobalTheory.T.continuous_cyclotomic_character_localGalois
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:05:14.341039+00:00
-- url     : https://prove2.me/theorems/6aac2f15-23fe-5deb-a534-02d85ad574a0
-- title:
--   T: continuous cyclotomic character local Galois
-- statement:
--   The T construction uses the continuous cyclotomic character local Galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCyclotomicCharacterLocalGaloisStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCyclotomicCharacterLocalGaloisStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCyclotomicCharacterLocalGalois
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_f6.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCyclotomicCharacterLocalGaloisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.FunctorialityH2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_cyclotomic_character_localGalois : ∀ {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] {G : Type} [Group G] [TopologicalSpace G], PadicCoeff p O → ∀ (i : G ≃ₜ* GK p K) {ε : G →* Oˣ}, IsCyc p K (carry i ε) → Continuous (fun g : G => ((ε g : Oˣ) : O)) := by sorry
