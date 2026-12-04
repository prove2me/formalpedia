-- Prove2me | Theorems.hex_92.hex_78.Thm_GlobalTheory_CompanionTheory_RswNoFrame_st_one
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.st_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:33:03.462355+00:00
-- url     : https://prove2.me/theorems/9278e696-811c-57f0-96be-076f4ff858ca
-- title:
--   Rsw No Frame: st one
-- statement:
--   The Rsw No Frame construction uses the st one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L34-L38

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
import Theorems.hex_bd.hex_51.Thm_GlobalTheory_TwoStepUnipotent_st_one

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

theorem GlobalTheory.CompanionTheory.RswNoFrame.st_one {n : Type*} [DecidableEq n] : st c (1 : Matrix n n R) = 1 := by sorry
