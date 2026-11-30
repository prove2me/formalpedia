-- Prove2me | Theorems.hex_92.hex_79.Thm_GlobalTheory_HermGauss_sum_eq_sum_orth
-- name    : GlobalTheory.HermGauss.sum_eq_sum_orth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:00:53.472127+00:00
-- url     : https://prove2.me/theorems/9279d647-0f4a-5c37-8d66-fbb4554d6953
-- title:
--   Herm Gauss: sum eq sum orth
-- statement:
--   The Herm Gauss construction uses the sum eq sum orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardMulCardOrth.lean#L89-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardMulCardOrth.lean#L89-L105

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumNormNeg
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixedStatement
import Definitions.hex_ce.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormCmPrimeInertPrimeSignStatement
import Definitions.hex_3b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompSurjective
import Definitions.hex_2f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardMulCardOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.HermGauss
variable {R : Type} [CommRing R] {σ : R →+* R} {M : Type} [AddCommGroup M] [Module R M]
  {φ : M → ℂ} {β : M → M → ℂ}

theorem GlobalTheory.HermGauss.sum_eq_sum_orth [Fintype M] (hc : ∀ x y, β x y = β y x) (hz : ∀ y, β 0 y = 1)
    (h1 : ∀ x y, φ (x + y) = φ x * φ y * β x y)
    (h2 : ∀ x x' y, β (x + x') y = β x y * β x' y) {X Y : Submodule R M}
    (hY : ∀ y, y ∈ Y ↔ ∀ x ∈ X, β y x = 1) (hX : ∀ x ∈ X, φ x = 1) :
    ∑ y, φ y = ∑ y : Y, φ y := by sorry
