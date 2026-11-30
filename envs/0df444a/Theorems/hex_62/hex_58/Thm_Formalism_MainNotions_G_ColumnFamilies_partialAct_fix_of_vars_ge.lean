-- Prove2me | Theorems.hex_62.hex_58.Thm_Formalism_MainNotions_G_ColumnFamilies_partialAct_fix_of_vars_ge
-- name    : Formalism.MainNotions.G.ColumnFamilies.partialAct_fix_of_vars_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:30:17.205163+00:00
-- url     : https://prove2.me/theorems/62589703-ef2e-5963-9984-7711e5e865b0
-- title:
--   Column Families: partial Act fix of vars ge
-- statement:
--   The Column Families construction uses the partial Act fix of vars ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExistsDominantTopWeightNonzero.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExistsDominantTopWeightNonzero.lean#L34-L44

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

theorem Formalism.MainNotions.G.ColumnFamilies.partialAct_fix_of_vars_ge (isVec : ℕ → Bool) (i : ℕ) (g gi : Matrix (Fin n) (Fin n) L)
    {Q : MvPolynomial (ℕ × Fin n) L} (hv : ∀ x ∈ Q.vars, i ≤ x.1) :
    actI isVec i g gi Q = Q := by sorry
