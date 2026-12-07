-- Prove2me | Theorems.hex_5b.hex_23.Thm_GlobalTheory_CompanionTheory_IwaRinv_measurableSet_integers
-- name    : GlobalTheory.CompanionTheory.IwaRinv.measurableSet_integers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:12.350828+00:00
-- url     : https://prove2.me/theorems/5b23c659-b163-5485-8433-b01d85259d79
-- title:
--   Iwa Rinv: measurable Set integers
-- statement:
--   The Iwa Rinv construction uses the measurable Set integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralIwasawaRightInvariant.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralIwasawaRightInvariant.lean#L67-L72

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

theorem GlobalTheory.CompanionTheory.IwaRinv.measurableSet_integers : MeasurableSet (𝒪[F] : Set F) := by sorry
