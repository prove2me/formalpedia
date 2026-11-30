-- Prove2me | Theorems.hex_b1.hex_64.Thm_GlobalTheory_CompanionTheory_SatakeBound_prod_varL_eq_monomial
-- name    : GlobalTheory.CompanionTheory.SatakeBound.prod_varL_eq_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:18.173612+00:00
-- url     : https://prove2.me/theorems/b1644705-2ec6-555a-ba1e-de1c0bd96727
-- title:
--   Satake Bound: prod var L eq monomial
-- statement:
--   The Satake Bound construction uses the prod var L eq monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeEsymmLMulSchur.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeEsymmLMulSchur.lean#L12-L19

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_30.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeEsymmLMulSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatakeBound.prod_varL_eq_monomial (S : Finset (Fin n)) :
    ∏ k ∈ S, varL k = monomial (lamS S) := by sorry
