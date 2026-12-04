-- Prove2me | Theorems.hex_6f.hex_32.Thm_GlobalTheory_CompanionTheory_RswNoFrame_hsum_herm
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.hsum_herm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:32:55.287801+00:00
-- url     : https://prove2.me/theorems/6f3286e4-4647-5ca7-9dea-725c7f65dd42
-- title:
--   Rsw No Frame: hsum herm
-- statement:
--   The Rsw No Frame construction uses the hsum herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L168-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L168-L171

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
variable {E : Type*} [Field E]

theorem GlobalTheory.CompanionTheory.RswNoFrame.hsum_herm {r t : ℕ} {c : E →+* E} {b : Matrix (Fin r) (Fin r) E} (hb : ∀ i j, c (b i j) = b j i) :
    ∀ i j, c (hsum t b i j) = hsum t b j i := by sorry
