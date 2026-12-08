-- Prove2me | Theorems.hex_6b.hex_a2.Thm_GlobalTheory_HtWittLow_size_minor_le
-- name    : GlobalTheory.HtWittLow.size_minor_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T22:01:25.369403+00:00
-- url     : https://prove2.me/theorems/6ba2eef8-4f92-5c38-a701-0c42b000b0a0
-- title:
--   Ht Witt Low: size minor le
-- statement:
--   The Ht Witt Low construction uses the size minor le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo.lean#L60-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo.lean#L60-L77

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_57.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVectorStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeighStatement
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.HtWittLow.size_minor_le {m k ρ : ℕ} (g : Matrix (Fin m) (Fin m) R) (e : Matrix (Fin m) (Fin ρ) R)
    (i₀ : Matrix (Fin m) (Fin k) R) (x : Fin k → R) (r : Fin ρ ⊕ Unit → Fin m) {H K X : ℝ≥0}
    (hg : ∀ i j, N (g i j) ≤ H) (he : ∀ i j, N (e i j) ≤ K) (hi : ∀ i j, N (i₀ i j) ≤ K) (hx : ∀ i, N (x i) ≤ X) :
    N ((g * fromCols e (replicateCol Unit (i₀ *ᵥ x))).submatrix r id).det ≤ cst κ m k ρ K * H ^ (ρ + 1) * X := by sorry
