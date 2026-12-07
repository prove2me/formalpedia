-- Prove2me | Theorems.hex_d7.hex_63.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_selfDual_transport_3a204d440909
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_selfDual_transport_3a204d440909
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:39:21.563709+00:00
-- url     : https://prove2.me/theorems/d7635960-dab7-580f-9144-ac58116b9590
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fth self Dual transport 3a204d440909: P2 M Global Theory Companion Theory Hypotheses  One V Fth self Dual transport 3a204d440909
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fth self Dual transport 3a204d440909 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fth self Dual transport 3a204d440909 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SelfDualTransport.lean#L66-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SelfDualTransport.lean#L66-L92

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_71.hex_4c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TraceGramDetNeZero
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_2a.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphRankOneTuples
import Definitions.hex_b1.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteComponentCoordinatesAction
import Definitions.hex_ac.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateBijectionTraceForm
import Definitions.hex_dc.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TupOfCv
import Definitions.hex_f0.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSchwartzBruhatCompactSupportNonzeroStatement
import Definitions.hex_e0.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SelfDualTransport
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c9.hex_06.Thm_GlobalTheory_CompanionTheory_SW_selfDual_transport
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Fth
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta
open scoped TensorProduct ENNReal Matrix NumberField.AdeleRing
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_selfDual_transport_3a204d440909 {V V' : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [MeasurableSpace V] [BorelSpace V] [AddCommGroup V'] [TopologicalSpace V'] [IsTopologicalAddGroup V']
    [MeasurableSpace V'] [BorelSpace V'] (e : V ≃ₜ V') (he : ∀ x y, e (x + y) = e x + e y)
    (χ : V → V → ℂ) (χ' : V' → V' → ℂ) (hχ : ∀ x y, χ' (e x) (e y) = χ x y) (μ : Measure V)
    (h : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.SelfDual μ χ) : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.SelfDual (μ.map e) χ' := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Fth».«selfDual_transport» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_selfDual_transport_3a204d440909
