-- Prove2me | Theorems.hex_a5.hex_e5.Thm_GlobalTheory_CompanionTheory_LFUDom_le_of_mul_pow_eq_pow
-- name    : GlobalTheory.CompanionTheory.LFUDom.le_of_mul_pow_eq_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:54.601484+00:00
-- url     : https://prove2.me/theorems/a5e5e0a0-0625-57b8-86ee-0b75c936f165
-- title:
--   LFUDom: le of mul pow eq pow
-- statement:
--   The LFUDom construction uses the le of mul pow eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowRepsDistinctCosets.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RowRepsDistinctCosets.lean#L16-L20

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_58.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowRepsDistinctCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFUDom.le_of_mul_pow_eq_pow {m n : ℕ} {y : F} (hy : y ∈ 𝒪[F])
    (h : y * (GLnLocal.uniformizer F : F) ^ n = (GLnLocal.uniformizer F : F) ^ m) : n ≤ m := by sorry
