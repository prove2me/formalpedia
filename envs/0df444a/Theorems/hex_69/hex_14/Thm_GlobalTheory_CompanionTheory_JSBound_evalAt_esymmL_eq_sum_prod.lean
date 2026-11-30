-- Prove2me | Theorems.hex_69.hex_14.Thm_GlobalTheory_CompanionTheory_JSBound_evalAt_esymmL_eq_sum_prod
-- name    : GlobalTheory.CompanionTheory.JSBound.evalAt_esymmL_eq_sum_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:51:58.940074+00:00
-- url     : https://prove2.me/theorems/6914e898-439d-5641-aa9b-7c6f83494d46
-- title:
--   JSBound: eval At esymm L eq sum prod
-- statement:
--   The JSBound construction uses the eval At esymm L eq sum prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SymmetricFunctionAbsoluteValues.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SymmetricFunctionAbsoluteValues.lean#L8-L18

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_60.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymmetricFunctionAbsoluteValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound

theorem GlobalTheory.CompanionTheory.JSBound.evalAt_esymmL_eq_sum_prod {n : ℕ} (z : Fin n → ℂˣ) (r : ℕ) :
    evalAt z (esymmL n r) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, (z i : ℂ) := by sorry
