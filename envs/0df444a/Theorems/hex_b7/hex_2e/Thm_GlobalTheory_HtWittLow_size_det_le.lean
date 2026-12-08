-- Prove2me | Theorems.hex_b7.hex_2e.Thm_GlobalTheory_HtWittLow_size_det_le
-- name    : GlobalTheory.HtWittLow.size_det_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:01:19.619039+00:00
-- url     : https://prove2.me/theorems/b72ef277-7a5d-5b12-bf57-7747b05ff38c
-- title:
--   Ht Witt Low: size det le
-- statement:
--   The Ht Witt Low construction uses the size det le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo.lean#L46-L54

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_57.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVectorStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeighStatement
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo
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
include hmul hone hneg hsum

theorem GlobalTheory.HtWittLow.size_det_le {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (c : ι → ℝ≥0) (h : ∀ i j, N (M i j) ≤ c j) :
    N M.det ≤ κ (Fintype.card (Equiv.Perm ι)) * ∏ j, c j := by sorry
