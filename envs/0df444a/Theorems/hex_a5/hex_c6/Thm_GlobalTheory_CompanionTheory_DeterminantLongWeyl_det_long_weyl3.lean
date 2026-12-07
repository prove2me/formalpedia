-- Prove2me | Theorems.hex_a5.hex_c6.Thm_GlobalTheory_CompanionTheory_DeterminantLongWeyl_det_long_weyl3
-- name    : GlobalTheory.CompanionTheory.DeterminantLongWeyl.det_long_weyl3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:06:26.05148+00:00
-- url     : https://prove2.me/theorems/a5c6adca-d2c9-5298-8790-22597518d5a6
-- title:
--   Determinant Long Weyl: det long weyl3
-- statement:
--   The Determinant Long Weyl construction uses the det long weyl3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusDetLongWeylBlock.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusDetLongWeylBlock.lean#L16-L18

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_6a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusDetLongWeylBlock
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DeterminantLongWeyl
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.DeterminantLongWeyl.det_long_weyl3 : ((GeneralLinearGroup.det (w3 : GL (Fin 3) F) : Fˣ) : F) = -1 := by sorry
