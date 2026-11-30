-- Prove2me | Theorems.hex_97.hex_fb.Thm_Formalism_MainNotions_G_ColumnFamilies_partialWeight_eq_zero_of_ge
-- name    : Formalism.MainNotions.G.ColumnFamilies.partialWeight_eq_zero_of_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:30:25.351713+00:00
-- url     : https://prove2.me/theorems/97fb1aaf-7cb5-51e1-9270-d98484714a16
-- title:
--   Column Families: partial Weight eq zero of ge
-- statement:
--   The Column Families construction uses the partial Weight eq zero of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExistsDominantTopWeightNonzero.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExistsDominantTopWeightNonzero.lean#L52-L57

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_02.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsDominantTopWeightNonzero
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
variable {L : Type} [CommRing L] {n : ℕ}

theorem Formalism.MainNotions.G.ColumnFamilies.partialWeight_eq_zero_of_ge (isVec : ℕ → Bool) (i : ℕ) {e : ℕ × Fin n →₀ ℕ} (h : ∀ x ∈ e.support, i ≤ x.1) :
    Finsupp.weight (wtI (n := n) isVec i) e = 0 := by sorry
