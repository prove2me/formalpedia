-- Prove2me | Theorems.hex_80.hex_c4.Thm_GlobalTheory_CompanionTheory_DeterminantLongWeyl_main
-- name    : GlobalTheory.CompanionTheory.DeterminantLongWeyl.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:55:20.859337+00:00
-- url     : https://prove2.me/theorems/80c44da2-923f-5ca7-87eb-f5e0322d1712
-- title:
--   Determinant Long Weyl: main
-- statement:
--   The Determinant Long Weyl construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusDetLongWeylBlock.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusDetLongWeylBlock.lean#L46-L53

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_6a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusDetLongWeylBlock
import Theorems.hex_05.hex_6b.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_main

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

theorem GlobalTheory.CompanionTheory.DeterminantLongWeyl.main : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (h : GL (Fin 2) F),
    mp (GeneralLinearGroup.det (w3 * tinv (em h))) 1 = mp (GeneralLinearGroup.det h) (-1) := by sorry
