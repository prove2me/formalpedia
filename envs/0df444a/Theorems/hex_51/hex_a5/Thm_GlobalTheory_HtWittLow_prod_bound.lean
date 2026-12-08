-- Prove2me | Theorems.hex_51.hex_a5.Thm_GlobalTheory_HtWittLow_prod_bound
-- name    : GlobalTheory.HtWittLow.prod_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:59:19.714359+00:00
-- url     : https://prove2.me/theorems/51a54849-9136-5913-be91-1a08b980f74b
-- title:
--   Ht Witt Low: prod bound
-- statement:
--   The Ht Witt Low construction uses the prod bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo.lean#L100-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo.lean#L100-L125

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_57.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVectorStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeighStatement
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtWittLow
open Matrix
open scoped NNReal
variable {R : Type} [CommRing R]
variable (N : R → ℝ≥0) (κ : ℕ → ℝ≥0) (hmul : ∀ x y, N (x * y) ≤ N x * N y) (hone : N 1 ≤ 1) (hneg : ∀ x, N (-x) = N x)
  (hsum : ∀ (ι : Type) [Fintype ι] (f : ι → R) (c : ℝ≥0), (∀ i, N (f i) ≤ c) → N (∑ i, f i) ≤ κ (Fintype.card ι) * c)

theorem GlobalTheory.HtWittLow.prod_bound {α β : Type} [Fintype α] (n : ℕ) {y c h x : α → ℝ≥0} {y' K h' x' : β → ℝ≥0}
    (h1 : ∀ w, y w ≤ c w * h w ^ n * x w) (h2 : ∀ v, y' v ≤ K v ^ n * h' v ^ n * x' v)
    (hK : ∀ᶠ v in Filter.cofinite, K v = 1) (hh : (Function.mulSupport h').Finite)
    (hy : ∀ᶠ v in Filter.cofinite, y' v = 1) (hx : ∀ᶠ v in Filter.cofinite, x' v ≤ 1) :
    (∏ w, y w) * ∏ᶠ v, y' v ≤
      ((∏ w, c w) * ∏ᶠ v, K v ^ n) * ((∏ w, h w) * ∏ᶠ v, h' v) ^ n * ((∏ w, x w) * ∏ᶠ v, x' v) := by sorry
