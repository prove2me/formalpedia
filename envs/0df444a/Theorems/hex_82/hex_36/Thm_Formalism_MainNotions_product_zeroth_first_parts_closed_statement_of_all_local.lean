-- Prove2me | Theorems.hex_82.hex_36.Thm_Formalism_MainNotions_product_zeroth_first_parts_closed_statement_of_all_local
-- name    : Formalism.MainNotions.product_zeroth_first_parts.closed_statement_of_all_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:17:21.6557+00:00
-- url     : https://prove2.me/theorems/82368e92-3a9c-56f5-ac6c-b5f1a2ff3508
-- title:
--   product zeroth first parts: closed statement of all local
-- statement:
--   The product zeroth first parts construction uses the closed statement of all local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L407-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L407-L409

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

theorem Formalism.MainNotions.product_zeroth_first_parts.closed_statement_of_all_local (h : RealisationStatementAll) (hSB : MinorProdSpanHasCompl) (𝒞 : Formalism.MainNotions.FamClass) : ClosedAbsoluteShare 𝒞 := by sorry
