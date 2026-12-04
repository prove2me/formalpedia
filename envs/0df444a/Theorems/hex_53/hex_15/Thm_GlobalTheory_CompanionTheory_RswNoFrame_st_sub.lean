-- Prove2me | Theorems.hex_53.hex_15.Thm_GlobalTheory_CompanionTheory_RswNoFrame_st_sub
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.st_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:32:07.160119+00:00
-- url     : https://prove2.me/theorems/5315f4aa-3f41-5256-a1bc-7b81ee3616c2
-- title:
--   Rsw No Frame: st sub
-- statement:
--   The Rsw No Frame construction uses the st sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L28-L29

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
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

theorem GlobalTheory.CompanionTheory.RswNoFrame.st_sub {m n : Type*} (A B : Matrix m n R) : st c (A - B) = st c A - st c B := by sorry
