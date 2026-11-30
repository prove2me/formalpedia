-- Prove2me | Theorems.hex_8b.hex_ab.Thm_GlobalTheory_K5_OkBasis_exists_eq_sum
-- name    : GlobalTheory.K5.OkBasis.exists_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:40.611225+00:00
-- url     : https://prove2.me/theorems/8babf056-7478-5458-aaad-a7ffd5d382d5
-- title:
--   Ok Basis: exists eq sum
-- statement:
--   The Ok Basis construction uses the exists eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L41-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L41-L86

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)

theorem GlobalTheory.K5.OkBasis.exists_eq_sum (φ : ℤ_[p] →+* L) (hφ : ∀ z, v (φ z) ≤ 1) (h1 : v (p : L) < 1) {ι : Type} [Fintype ι]
    (b : ι → L) (hb : ∀ i, v (b i) ≤ 1)
    (h : ∀ x, v x ≤ 1 → ∃ (l : ι → ℤ_[p]) (y : L), v y ≤ 1 ∧ x = ∑ i, b i * φ (l i) + p * y)
    (x : L) (hx : v x ≤ 1) : ∃ l : ι → ℤ_[p], x = ∑ i, b i * φ (l i) := by sorry
