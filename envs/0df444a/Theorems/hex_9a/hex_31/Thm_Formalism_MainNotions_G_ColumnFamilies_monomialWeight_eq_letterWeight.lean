-- Prove2me | Theorems.hex_9a.hex_31.Thm_Formalism_MainNotions_G_ColumnFamilies_monomialWeight_eq_letterWeight
-- name    : Formalism.MainNotions.G.ColumnFamilies.monomialWeight_eq_letterWeight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:04:57.521086+00:00
-- url     : https://prove2.me/theorems/9a31c330-ad95-5c3d-b736-bdcccedb3050
-- title:
--   Column Families: monomial Weight eq letter Weight
-- statement:
--   The Column Families construction uses the monomial Weight eq letter Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/TorusComponentMemDominatedWeightPolynomials.lean#L186-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/TorusComponentMemDominatedWeightPolynomials.lean#L186-L209

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_3c.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_TorusComponentMemDominatedWeightPolynomials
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.G.ColumnFamilies.monomialWeight_eq_letterWeight {N n : ℕ} (LL : Letters (Fin N)) (i : ℕ) (m : Fin N × Fin n →₀ ℕ) :
    Finsupp.weight (wtI (isV LL) i) (m.mapDomain (iv N n)) = wtS LL {j : Fin N | j.val < i} m := by sorry
