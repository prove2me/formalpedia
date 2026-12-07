-- Prove2me | Theorems.hex_7e.hex_c8.Thm_GlobalTheory_CompanionTheory_NormModulus_modulus_map_le_one
-- name    : GlobalTheory.CompanionTheory.NormModulus.modulus_map_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:23:33.812663+00:00
-- url     : https://prove2.me/theorems/7ec8f8fc-8aae-54e8-a51a-d302d5496385
-- title:
--   Norm Modulus: modulus map le one
-- statement:
--   The Norm Modulus construction uses the modulus map le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilModulusHypothesis.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilModulusHypothesis.lean#L52-L64

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormModulus
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.NormModulus.modulus_map_le_one (hc : Continuous (algebraMap F E)) {a : F} (ha : modulus a ≤ 1) :
    modulus (algebraMap F E a) ≤ 1 := by sorry
