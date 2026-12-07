-- Prove2me | Theorems.hex_cd.hex_dc.Thm_GlobalTheory_CompanionTheory_IwaHaar_iwM_coset
-- name    : GlobalTheory.CompanionTheory.IwaHaar.iwM_coset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:42.442565+00:00
-- url     : https://prove2.me/theorems/cddc9834-e034-57b5-a501-47551e3b605f
-- title:
--   Iwa Haar: iw M coset
-- statement:
--   The Iwa Haar construction uses the iw M coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaHaarMeasureDecomposition.lean#L269-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaHaarMeasureDecomposition.lean#L269-L288

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
attribute [local instance] secondCountable_units GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
attribute [local instance] finite_restrict
attribute [local instance] haar_inst
attribute [local instance] right_inst

theorem GlobalTheory.CompanionTheory.IwaHaar.iwM_coset (ψ : AddChar F Circle) (g : GL (Fin 2) F) :
    iwM ψ {h | g⁻¹ * h ∈ GLnLocal.integralGL F 2} = iwM ψ (GLnLocal.integralGL F 2 : Set (GL (Fin 2) F)) := by sorry
