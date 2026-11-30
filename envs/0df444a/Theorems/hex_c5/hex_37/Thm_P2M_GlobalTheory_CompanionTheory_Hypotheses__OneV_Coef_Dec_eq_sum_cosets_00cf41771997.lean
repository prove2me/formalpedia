-- Prove2me | Theorems.hex_c5.hex_37.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_eq_sum_cosets_00cf41771997
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_eq_sum_cosets_00cf41771997
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:01:32.3237+00:00
-- url     : https://prove2.me/theorems/c537aff0-e2c4-405f-9e2a-238e896d4909
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec eq sum cosets 00cf41771997: P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec eq sum cosets 00cf41771997
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec eq sum cosets 00cf41771997 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec eq sum cosets 00cf41771997 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SchwartzBruhatEqSumPure.lean#L45-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SchwartzBruhatEqSumPure.lean#L45-L83

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_f6.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_AdmCpt
import Definitions.hex_a2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SchwartzBruhatEqSumPure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Dec
open PI.VolStabS.PositiveNearLattice PI.VolStabS.AdmissibleCompactSupport
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_eq_sum_cosets_00cf41771997 {φ : V → ℂ} (hφ : HasCompactSupport φ) (L : AddSubgroup V) (hL : IsOpen (L : Set V))
    (hinv : ∀ x, ∀ l ∈ L, φ (x + l) = φ x) :
    ∃ s : Finset V, ∀ x, φ x = ∑ a ∈ s, φ a * Set.indicator {y | y - a ∈ L} (fun _ => (1 : ℂ)) x := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Dec».«eq_sum_cosets» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_eq_sum_cosets_00cf41771997
