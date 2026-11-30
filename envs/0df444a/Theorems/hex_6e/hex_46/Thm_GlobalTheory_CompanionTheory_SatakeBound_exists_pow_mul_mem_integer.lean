-- Prove2me | Theorems.hex_6e.hex_46.Thm_GlobalTheory_CompanionTheory_SatakeBound_exists_pow_mul_mem_integer
-- name    : GlobalTheory.CompanionTheory.SatakeBound.exists_pow_mul_mem_integer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:52:16.478153+00:00
-- url     : https://prove2.me/theorems/6e466e7c-1417-5db3-8db2-9c6b20346362
-- title:
--   Satake Bound: exists pow mul mem integer
-- statement:
--   The Satake Bound construction uses the exists pow mul mem integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPowMulMemInteger.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPowMulMemInteger.lean#L14-L33

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_77.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPowMulMemInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal MeasureTheory
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open GroundTheory.Automorphic.GLnLocal

theorem GlobalTheory.CompanionTheory.SatakeBound.exists_pow_mul_mem_integer (a : F) :
    ∃ M : ℕ, (uniformizer F : F) ^ M * a ∈ 𝒪[F] := by sorry
