-- Prove2me | Theorems.hex_6c.hex_c5.Thm_Formalism_MainNotions_G_ColumnFamilies_restOne_of
-- name    : Formalism.MainNotions.G.ColumnFamilies.restOne_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:05:10.346055+00:00
-- url     : https://prove2.me/theorems/6cc58c13-7ae1-56cd-8f5e-4c120d4b0fb9
-- title:
--   Column Families: rest One of
-- statement:
--   The Column Families construction uses the rest One of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/CardPathIndexWeightMemEqMulChoose.lean#L152-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/CardPathIndexWeightMemEqMulChoose.lean#L152-L186

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_18.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_CardPathIndexWeightMemEqMulChoose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
variable {n : ℕ}

theorem Formalism.MainNotions.G.ColumnFamilies.restOne_of (hW : RestWord) (hT : RestTop) (hF : RestSplit) : RestOne := by sorry
