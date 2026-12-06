-- Prove2me | Theorems.hex_c4.hex_00.Thm_GlobalTheory_AdelicMatFourier_eq_zero_of_psi_trace
-- name    : GlobalTheory.AdelicMatFourier.eq_zero_of_psi_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:54:35.936611+00:00
-- url     : https://prove2.me/theorems/c40096e3-04b0-5163-a7b9-5f741b39d2dd
-- title:
--   Adelic Mat Fourier: eq zero of psi trace
-- statement:
--   The Adelic Mat Fourier construction uses the eq zero of psi trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFourierEqZero.lean#L216-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFourierEqZero.lean#L216-L246

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_ef.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFourierEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory BoundedContinuousFunction
open scoped NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdelicMatFourier
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.AdelicMatFourier.eq_zero_of_psi_trace (hψ : IsStdChar D ψ (-1)) (z : AE D)
    (h : ∀ w : AE D, ψ (Algebra.trace (AF D.host.F) (AE D) (w * z)) = 1) : z = 0 := by sorry
