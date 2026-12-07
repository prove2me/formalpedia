-- Prove2me | Theorems.hex_97.hex_ce.Thm_GlobalTheory_CompanionTheory_GJTwo_WhB_modulus_det_integral
-- name    : GlobalTheory.CompanionTheory.GJTwo.WhB.modulus_det_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:11.26913+00:00
-- url     : https://prove2.me/theorems/97ceba63-4481-5df3-9043-50623daffeb6
-- title:
--   Wh B: modulus det integral
-- statement:
--   The Wh B construction uses the modulus det integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTemperedBoundDetOne.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTemperedBoundDetOne.lean#L15-L30

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.WhB
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJTwo.WhB.modulus_det_integral {k : GL (Fin 2) F} (hk : k ∈ GLnLocal.integralGL F 2) :
    modulus ((k.val).det) = 1 := by sorry
