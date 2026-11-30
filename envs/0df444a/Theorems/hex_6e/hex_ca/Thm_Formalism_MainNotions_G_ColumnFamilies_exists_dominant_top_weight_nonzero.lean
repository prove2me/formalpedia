-- Prove2me | Theorems.hex_6e.hex_ca.Thm_Formalism_MainNotions_G_ColumnFamilies_exists_dominant_top_weight_nonzero
-- name    : Formalism.MainNotions.G.ColumnFamilies.exists_dominant_top_weight_nonzero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:37:07.831274+00:00
-- url     : https://prove2.me/theorems/6ecae8c4-4293-4922-920e-b0492bef994b
-- title:
--   Column Families: exists dominant top weight nonzero
-- statement:
--   The Column Families construction uses the exists dominant top weight nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExistsDominantTopWeightNonzero.lean#L142-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExistsDominantTopWeightNonzero.lean#L142-L179

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_02.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsDominantTopWeightNonzero
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
open A3ev DominanceOrderLemmas

theorem Formalism.MainNotions.G.ColumnFamilies.exists_dominant_top_weight_nonzero (k : Type) [Field k] (n N : ℕ) (isVec : ℕ → Bool) (B : ℕ → ℕ)
    (c : PathIdx n N isVec B →₀ k) (x₁ : PathIdx n N isVec B) (hx₁ : x₁ ∈ c.support) :
    ∃ μ₀, Antitone μ₀ ∧ DomLe (x₁.1.1 N) μ₀ ∧
      evC k n isVec μ₀ (c.sum fun x a => a • psiPath k isVec x.1.1 N x.1.2) ≠ 0 := by sorry
