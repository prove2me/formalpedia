-- Prove2me | Theorems.hex_4a.hex_ee.Thm_Formalism_MainNotions_G_ColumnFamilies_partialAct_eq_fullAct_of_vars_lt
-- name    : Formalism.MainNotions.G.ColumnFamilies.partialAct_eq_fullAct_of_vars_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:15:15.54283+00:00
-- url     : https://prove2.me/theorems/4aee079c-0806-588c-a71c-ca86aadbed25
-- title:
--   Column Families: partial Act eq full Act of vars lt
-- statement:
--   The Column Families construction uses the partial Act eq full Act of vars lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExistsDominantTopWeightNonzero.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExistsDominantTopWeightNonzero.lean#L20-L32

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

theorem Formalism.MainNotions.G.ColumnFamilies.partialAct_eq_fullAct_of_vars_lt (isVec : ℕ → Bool) (i : ℕ) (g gi : Matrix (Fin n) (Fin n) L)
    {P : MvPolynomial (ℕ × Fin n) L} (hv : ∀ x ∈ P.vars, x.1 < i) :
    actI isVec i g gi P = actAll isVec g gi P := by sorry
