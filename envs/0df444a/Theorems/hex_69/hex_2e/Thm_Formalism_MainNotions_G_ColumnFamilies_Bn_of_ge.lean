-- Prove2me | Theorems.hex_69.hex_2e.Thm_Formalism_MainNotions_G_ColumnFamilies_Bn_of_ge
-- name    : Formalism.MainNotions.G.ColumnFamilies.Bn_of_ge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:57:41.346393+00:00
-- url     : https://prove2.me/theorems/692ea3fa-0cb8-5577-8612-85609cccef72
-- title:
--   Column Families: Bn of ge
-- statement:
--   The Column Families construction uses the Bn of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/PeBnOfLt.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/PeBnOfLt.lean#L18-L18

import Definitions.hex_16.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestPathFrom
import Definitions.hex_9f.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_PeBnOfLt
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.ColumnFamilies.Bn_of_ge {N : ℕ} (B : Fin N → ℕ) {i : ℕ} (h : ¬ i < N) : Bn B i = 0 := by sorry
