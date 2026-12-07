-- Prove2me | Theorems.hex_67.hex_83.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_mp_neg_two
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.mp_neg_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:48.628693+00:00
-- url     : https://prove2.me/theorems/67832543-97b1-5df9-ba5f-57fc65335c6e
-- title:
--   Jac: mp neg two
-- statement:
--   The Jac construction uses the mp neg two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverse.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverse.lean#L96-L103

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_f2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.mp_neg_two (g : GL (Fin 2) F) :
    mp (GeneralLinearGroup.det g) (-2) = ((((modulus (g.val).det)⁻¹ ^ 2 : ℝ≥0) : ℝ) : ℂ) := by sorry
