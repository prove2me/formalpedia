-- Prove2me | Theorems.hex_75.hex_b8.Thm_GlobalTheory_CompanionTheory_JSBound_exists_unif_pow_mul_mem
-- name    : GlobalTheory.CompanionTheory.JSBound.exists_unif_pow_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:52:01.146081+00:00
-- url     : https://prove2.me/theorems/75b81cce-4759-5fed-b7c5-6968906bca22
-- title:
--   JSBound: exists unif pow mul mem
-- statement:
--   The JSBound construction uses the exists unif pow mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnAverageQuasiInvariant.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnAverageQuasiInvariant.lean#L21-L31

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_be.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnAverageQuasiInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.JSBound.exists_unif_pow_mul_mem (x : F) : ∃ m : ℕ, (uniformizer F : F) ^ m * x ∈ 𝒪[F] := by sorry
