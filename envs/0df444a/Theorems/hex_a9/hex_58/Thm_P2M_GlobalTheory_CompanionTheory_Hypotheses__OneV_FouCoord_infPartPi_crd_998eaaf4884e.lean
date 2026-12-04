-- Prove2me | Theorems.hex_a9.hex_58.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_infPartPi_crd_998eaaf4884e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_infPartPi_crd_998eaaf4884e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:56:47.81364+00:00
-- url     : https://prove2.me/theorems/a9583d5c-6dd4-55d8-9f1e-446d06a37172
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord inf Part Pi crd 998eaaf4884e: P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord inf Part Pi crd 998eaaf4884e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord inf Part Pi crd 998eaaf4884e construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord inf Part Pi crd 998eaaf4884e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L241-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L241-L248

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
set_option synthInstance.maxSize 1000
set_option maxSynthPendingDepth 1
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_infPartPi_crd_998eaaf4884e {d : ℕ} (b : Module.Basis (Fin d) F E) {M : ℕ}
    (X : Fin 1 → Fin M → AF F ⊗[F] E) :
    infPartPi (crd (AF F) b M X) = crdInf b M (projInf X) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«FouCoord».«infPartPi_crd» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_infPartPi_crd_998eaaf4884e
