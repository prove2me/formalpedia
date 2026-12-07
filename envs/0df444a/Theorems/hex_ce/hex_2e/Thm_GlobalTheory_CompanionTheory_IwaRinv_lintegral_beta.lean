-- Prove2me | Theorems.hex_ce.hex_2e.Thm_GlobalTheory_CompanionTheory_IwaRinv_lintegral_beta
-- name    : GlobalTheory.CompanionTheory.IwaRinv.lintegral_beta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:18.292101+00:00
-- url     : https://prove2.me/theorems/ce2e793d-5a5e-52e0-a0ff-4140f998405b
-- title:
--   Iwa Rinv: lintegral beta
-- statement:
--   The Iwa Rinv construction uses the lintegral beta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralIwasawaRightInvariant.lean#L77-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralIwasawaRightInvariant.lean#L77-L89

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_80.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaRightInvariant
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2ZetaUnfolding
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaRinv
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
attribute [local instance] GlobalTheory.CompanionTheory.IwaHaar.secondCountable_units GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
  GlobalTheory.CompanionTheory.IwaHaar.haar_inst GlobalTheory.CompanionTheory.IwaHaar.right_inst

theorem GlobalTheory.CompanionTheory.IwaRinv.lintegral_beta (ψ : AddChar F Circle) (h : GL (Fin 2) F) :
    ∫⁻ y, beta ψ (uni2 y * h) ∂selfDualMeasure ψ = 1 := by sorry
