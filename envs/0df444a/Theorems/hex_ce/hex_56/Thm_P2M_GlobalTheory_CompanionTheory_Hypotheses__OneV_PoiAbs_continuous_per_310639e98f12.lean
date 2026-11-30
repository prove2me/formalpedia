-- Prove2me | Theorems.hex_ce.hex_56.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_continuous_per_310639e98f12
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_continuous_per_310639e98f12
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:33:30.280894+00:00
-- url     : https://prove2.me/theorems/ce5639b1-4f74-57cf-80a3-4b4987b46c78
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs continuous per 310639e98f12: P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs continuous per 310639e98f12
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs continuous per 310639e98f12 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs continuous per 310639e98f12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralEqTsumFd.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralEqTsumFd.lean#L24-L32

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_dd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqZeroOfFourierCoefficientsVanish
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_d7.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralEqTsumFd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open scoped TensorProduct ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.PoiAbs
variable {V C : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
  [T2Space V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [AddCommGroup C] [Countable C]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_continuous_per_310639e98f12 {ι : C →+ V} {f : V → ℂ} (hf : Continuous f) (h : UnifSummable ι f) :
    Continuous (per ι f) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«PoiAbs».«continuous_per» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_continuous_per_310639e98f12
