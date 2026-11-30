-- Prove2me | Theorems.hex_88.hex_6e.Thm_Formalism_MainNotions_product_zeroth_first_parts_N_even
-- name    : Formalism.MainNotions.product_zeroth_first_parts.N_even
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:08:02.098057+00:00
-- url     : https://prove2.me/theorems/886e3a70-87ea-596c-af50-a5a003ff958f
-- title:
--   product zeroth first parts: N even
-- statement:
--   The product zeroth first parts construction uses the N even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L303-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L303-L305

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

theorem Formalism.MainNotions.product_zeroth_first_parts.N_even (R : Formalism.BasicNotions.Ranks) (j : ℕ) : Even (R.N j) := by sorry
