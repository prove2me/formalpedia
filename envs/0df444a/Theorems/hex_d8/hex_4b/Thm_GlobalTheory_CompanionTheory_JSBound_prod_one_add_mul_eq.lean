-- Prove2me | Theorems.hex_d8.hex_4b.Thm_GlobalTheory_CompanionTheory_JSBound_prod_one_add_mul_eq
-- name    : GlobalTheory.CompanionTheory.JSBound.prod_one_add_mul_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:52:00.850996+00:00
-- url     : https://prove2.me/theorems/d84be3ae-9b41-5c41-94bf-c0c18e2d40c0
-- title:
--   JSBound: prod one add mul eq
-- statement:
--   The JSBound construction uses the prod one add mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SymmetricFunctionAbsoluteValues.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SymmetricFunctionAbsoluteValues.lean#L20-L30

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

theorem GlobalTheory.CompanionTheory.JSBound.prod_one_add_mul_eq {n : ℕ} (w : Fin n → ℂ) (t : ℂ) :
    ∏ j, (1 + t * w j) = ∑ r ∈ Finset.range (n + 1),
      t ^ r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, w i := by sorry
