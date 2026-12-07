-- Prove2me | Theorems.hex_b3.hex_2d.Thm_GlobalTheory_CompanionTheory_Chain_Meas_integrable_cutMeas
-- name    : GlobalTheory.CompanionTheory.Chain.Meas.integrable_cutMeas
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:39:50.625289+00:00
-- url     : https://prove2.me/theorems/b32dd6ed-9a57-5711-9d2a-7c4305ae85b3
-- title:
--   Meas: integrable cut Meas
-- statement:
--   The Meas construction uses the integrable cut Meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/TwistedFlags/WittDecompositionZeroSectionEmbedEqOne.lean#L1025-L1028
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/TwistedFlags/WittDecompositionZeroSectionEmbedEqOne.lean#L1025-L1028

import Mathlib
import Definitions.hex_10.hex_ea.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_IsOrthSplit
import Definitions.hex_11.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormalFrame0
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_5e.hex_31.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_WittDecompositionZeroSectionEmbedEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mi MeasureTheory NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Doubling
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.CompanionTheory.Chain.Meas
variable {F : Frames D} (M : Meas F)

theorem GlobalTheory.CompanionTheory.Chain.Meas.integrable_cutMeas {j : ℕ} {β : GA D (D.sp.Y j) → ℝ} (hβ : M.IsCut j β) (Φ : GA D (D.sp.Y j) → ℂ) :
    Integrable Φ (M.cutMeas j β) ↔ Integrable (fun g => (β g : ℂ) * Φ g) (M.μY j) := by sorry
