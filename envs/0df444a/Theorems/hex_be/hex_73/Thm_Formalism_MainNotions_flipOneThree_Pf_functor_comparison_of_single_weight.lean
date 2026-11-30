-- Prove2me | Theorems.hex_be.hex_73.Thm_Formalism_MainNotions_flipOneThree_Pf_functor_comparison_of_single_weight
-- name    : Formalism.MainNotions.flipOneThree.Pf.functor_comparison_of_single_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:59.036234+00:00
-- url     : https://prove2.me/theorems/be73b161-e2e4-5504-91da-3dca3bcb2617
-- title:
--   Pf: functor comparison of single weight
-- statement:
--   The Pf construction uses the functor comparison of single weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FunctorComparisonOfSingleWeight.lean#L45-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FunctorComparisonOfSingleWeight.lean#L45-L205

import Definitions.hex_32.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ProdSmulPowT
import Definitions.hex_39.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SingleWeightLatticeComparison
import Definitions.hex_c0.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OneMemDualWeyl
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.functor_comparison_of_single_weight (hIOe : ExistsIO) (hPRe : ExistsPR) (hK2 : RegroupP) (h : SingleWeightLatticeComparison) : LatticeFunctorComparison := by sorry
