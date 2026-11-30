-- Prove2me | Theorems.hex_66.hex_89.Thm_Formalism_MainNotions_product_zeroth_first_parts_family_statement_of_all_bounds
-- name    : Formalism.MainNotions.product_zeroth_first_parts.family_statement_of_all_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:08:14.042668+00:00
-- url     : https://prove2.me/theorems/6689b9c8-3bac-5acf-ab44-67811b2b3d5b
-- title:
--   product zeroth first parts: family statement of all bounds
-- statement:
--   The product zeroth first parts construction uses the family statement of all bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L399-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L399-L405

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts
open Formalism.BasicNotions

theorem Formalism.MainNotions.product_zeroth_first_parts.family_statement_of_all_bounds {C : ℝ} (h : ExportAllConjugates C) (h4 : Conclusion4) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (CH : ℝ) :
    KudlaFamilyStatement C Fm CH := by sorry
