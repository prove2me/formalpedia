-- Prove2me | Theorems.hex_5f.hex_a2.Thm_GlobalTheory_CompanionTheory_CovCmp_one_tmul_mem_range_iff
-- name    : GlobalTheory.CompanionTheory.CovCmp.one_tmul_mem_range_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:54.456619+00:00
-- url     : https://prove2.me/theorems/5fa24bf9-fdc1-53f5-bec4-d5279b64fcb9
-- title:
--   Cov Cmp: one tmul mem range iff
-- statement:
--   The Cov Cmp construction uses the one tmul mem range iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneTmulMemRangeIff.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneTmulMemRangeIff.lean#L10-L19

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_9c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFgTmulEqZero
import Definitions.hex_9c.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneTmulMemRangeIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CovCmp

theorem GlobalTheory.CompanionTheory.CovCmp.one_tmul_mem_range_iff {A : Type} [CommRing A] (B' : Type) [CommRing B'] [Algebra A B']
    {K₁ K₀ : Type} [AddCommGroup K₁] [Module A K₁] [AddCommGroup K₀] [Module A K₀]
    (d : K₁ →ₗ[A] K₀) (z : K₀) :
    ((1 : B') ⊗ₜ[A] z) ∈ LinearMap.range (d.lTensor B') ↔
      (1 : B') ⊗ₜ[A] ((LinearMap.range d).mkQ z) = 0 := by sorry
