-- Prove2me | Theorems.hex_57.hex_c8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_selfDual_eq_ba210969e67c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_selfDual_eq_ba210969e67c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:39:25.863264+00:00
-- url     : https://prove2.me/theorems/57c8ffea-2e05-5501-a2bf-606628b470e8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fth self Dual eq ba210969e67c: P2 M Global Theory Companion Theory Hypotheses  One V Fth self Dual eq ba210969e67c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fth self Dual eq ba210969e67c construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fth self Dual eq ba210969e67c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SelfDualTransport.lean#L25-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SelfDualTransport.lean#L25-L64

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
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_selfDual_eq_ba210969e67c (G : Matrix ι ι F) (hs : G.IsSymm) (hG : G.det ≠ 0) (ν : Measure (ι → 𝔸[F]))
    (h : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.SelfDual ν (chiG G)) : ν = adeleMeasurePi F := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Fth».«selfDual_eq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_selfDual_eq_ba210969e67c
