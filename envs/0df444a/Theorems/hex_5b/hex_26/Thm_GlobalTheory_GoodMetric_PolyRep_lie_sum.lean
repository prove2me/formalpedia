-- Prove2me | Theorems.hex_5b.hex_26.Thm_GlobalTheory_GoodMetric_PolyRep_lie_sum
-- name    : GlobalTheory.GoodMetric.PolyRep.lie_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:45:20.294926+00:00
-- url     : https://prove2.me/theorems/5b26a709-265f-5a0a-a721-c3a4ebc18972
-- title:
--   Poly Rep: lie sum
-- statement:
--   The Poly Rep construction uses the lie sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialMatrixFamilyRepLieDirectSum.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialMatrixFamilyRepLieDirectSum.lean#L12-L22

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_0e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieDirectSum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.PolyRep

theorem GlobalTheory.GoodMetric.PolyRep.lie_sum {ι : Type} [Fintype ι] {m : ι → ℕ} (ρ σ : PolyRep m) {R : Type} [CommRing R]
    (A : Mat m R) :
    (ρ.sum σ).lie A = blockSum (ρ.lie A) (σ.lie A) := by sorry
