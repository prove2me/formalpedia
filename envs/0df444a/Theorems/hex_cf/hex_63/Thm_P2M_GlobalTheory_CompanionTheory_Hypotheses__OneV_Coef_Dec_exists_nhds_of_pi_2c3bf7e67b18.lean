-- Prove2me | Theorems.hex_cf.hex_63.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_exists_nhds_of_pi_2c3bf7e67b18
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_exists_nhds_of_pi_2c3bf7e67b18
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:46:17.239687+00:00
-- url     : https://prove2.me/theorems/cf633ac5-44f0-56a2-a372-51451eb6b874
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec exists nhds of pi 2c3bf7e67b18: P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec exists nhds of pi 2c3bf7e67b18
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec exists nhds of pi 2c3bf7e67b18 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec exists nhds of pi 2c3bf7e67b18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SchwartzBruhatEqSumPure.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SchwartzBruhatEqSumPure.lean#L87-L92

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_exists_nhds_of_pi_2c3bf7e67b18 {ι X : Type} [Finite ι] [TopologicalSpace X] {x : X} {U : Set (ι → X)}
    (hU : U ∈ 𝓝 (fun _ => x)) : ∃ W ∈ 𝓝 x, ∀ c : ι → X, (∀ i, c i ∈ W) → c ∈ U := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Dec».«exists_nhds_of_pi» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_exists_nhds_of_pi_2c3bf7e67b18
