-- Prove2me | Theorems.hex_72.hex_1b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_exists_box_subset_42a33f139088
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_exists_box_subset_42a33f139088
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:46:48.513524+00:00
-- url     : https://prove2.me/theorems/721be9c3-fd20-5078-ae3a-0cee300f32c9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec exists box subset 42a33f139088: P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec exists box subset 42a33f139088
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec exists box subset 42a33f139088 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec exists box subset 42a33f139088 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SchwartzBruhatEqSumPure.lean#L102-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SchwartzBruhatEqSumPure.lean#L102-L146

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
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_exists_box_subset_42a33f139088 {W : Set (Af F)} (hW : W ∈ 𝓝 (0 : Af F)) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 F))) (P : ∀ v : HeightOneSpectrum (𝓞 F), OpenAddSubgroup (Fv F v)),
      (∀ v, P v ≤ intSub v) ∧ (∀ v, v ∉ T → P v = intSub v) ∧ {y : Af F | ∀ v, y v ∈ P v} ⊆ W := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Dec».«exists_box_subset» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_exists_box_subset_42a33f139088
