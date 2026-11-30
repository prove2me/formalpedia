-- Prove2me | Theorems.hex_ac.hex_f0.Thm_GlobalTheory_FunctorialityH2_bijective_phi_quot_pow
-- name    : GlobalTheory.FunctorialityH2.bijective_phi_quot_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:42:12.914608+00:00
-- url     : https://prove2.me/theorems/acf0749d-f5f0-5b6f-9e5b-bb26b090327e
-- title:
--   Functoriality H2: bijective phi quot pow
-- statement:
--   The Functoriality H2 construction uses the bijective phi quot pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EveryGeneratorH2Twist.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EveryGeneratorH2Twist.lean#L12-L22

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_f6.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCyclotomicCharacterLocalGaloisStatement
import Definitions.hex_36.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiInjectiveQuotientH2Statement
import Definitions.hex_2f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2QuotientFiniteCardStatement
import Definitions.hex_32.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EveryGeneratorH2Twist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.FunctorialityH2
open GlobalTheory GlobalTheory.FunctorialityH2

theorem GlobalTheory.FunctorialityH2.bijective_phi_quot_pow : ∀ {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O] {G : Type} [Group G] [TopologicalSpace G], Formalism.GaloisCohomology.LocalTateDualityK → FiniteDimensional ℚ_[p] K → PadicCoeff p O → ∀ (i : G ≃ₜ* GK p K) {ε : G →* Oˣ}, IsCyc p K (carry i ε) → ∀ z : H2 (twist ε O), Function.Bijective (fun a : O => a • z) → ∀ k : ℕ, Function.Bijective (phi ε z (O ⧸ IsLocalRing.maximalIdeal O ^ k)) := by sorry
