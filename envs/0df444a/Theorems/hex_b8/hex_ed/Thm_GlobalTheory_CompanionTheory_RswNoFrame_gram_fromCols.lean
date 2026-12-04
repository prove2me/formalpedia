-- Prove2me | Theorems.hex_b8.hex_ed.Thm_GlobalTheory_CompanionTheory_RswNoFrame_gram_fromCols
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.gram_fromCols
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:31:56.015582+00:00
-- url     : https://prove2.me/theorems/b8eda34d-ceb6-5b71-b389-f058dfabe353
-- title:
--   Rsw No Frame: gram from Cols
-- statement:
--   The Rsw No Frame construction uses the gram from Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L50-L55

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
import Theorems.hex_4a.hex_28.Thm_GlobalTheory_GramSubmodular_gram_fromCols
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswNoFrame
variable {R : Type*} [CommRing R] (c : R →+* R)
variable {c}

theorem GlobalTheory.CompanionTheory.RswNoFrame.gram_fromCols {N m n : Type*} [Fintype N] [Fintype m] [Fintype n] (G : Matrix N N R)
    (A : Matrix N m R) (B : Matrix N n R) :
    st c (fromCols A B) * G * fromCols A B =
      fromBlocks (st c A * G * A) (st c A * G * B) (st c B * G * A) (st c B * G * B) := by sorry
