-- Prove2me | Theorems.hex_d1.hex_db.Thm_GlobalTheory_CompanionTheory_GJTwo_WhB_modulus_mul_of_det_one
-- name    : GlobalTheory.CompanionTheory.GJTwo.WhB.modulus_mul_of_det_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:51.502058+00:00
-- url     : https://prove2.me/theorems/d1dbe5f2-757a-5358-a6ca-219bcaffb06c
-- title:
--   Wh B: modulus mul of det one
-- statement:
--   The Wh B construction uses the modulus mul of det one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTemperedBoundDetOne.lean#L95-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTemperedBoundDetOne.lean#L95-L104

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

theorem GlobalTheory.CompanionTheory.GJTwo.WhB.modulus_mul_of_det_one (x : F) (a b : Fˣ) {k : GL (Fin 2) F}
    (hk : k ∈ GLnLocal.integralGL F 2) (hd : ((uni2 x * dg2 a b * k).val).det = 1) :
    (modulus (a : F) : ℝ) * (modulus (b : F) : ℝ) = 1 := by sorry
