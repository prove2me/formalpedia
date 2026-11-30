-- Prove2me | Theorems.hex_62.hex_60.Thm_GlobalTheory_VDiv_nonempty_iso_of_rel
-- name    : GlobalTheory.VDiv.nonempty_iso_of_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:45:40.450812+00:00
-- url     : https://prove2.me/theorems/6260c4a8-da7e-4d19-992a-cd5a2525eea1
-- title:
--   VDiv: nonempty iso of rel
-- statement:
--   The VDiv construction uses the nonempty iso of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L428-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L428-L431

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Module Matrix
open GlobalTheory GlobalTheory.VDiv
variable {R : Type} [CommRing R] {σ : R ≃+* R} {ϖ : R}
variable {n : ℕ}
variable [NeZero n]

theorem GlobalTheory.VDiv.nonempty_iso_of_rel (hϖ : σ ϖ = ϖ) (hreg : ϖ ∈ nonZeroDivisors R) {β β' : BsetInt n ϖ}
    (h : (sigmaSetoid n σ ϖ) β β') : Nonempty (RelDieudonne.Iso (dieu σ hϖ β) (dieu σ hϖ β')) := by sorry
