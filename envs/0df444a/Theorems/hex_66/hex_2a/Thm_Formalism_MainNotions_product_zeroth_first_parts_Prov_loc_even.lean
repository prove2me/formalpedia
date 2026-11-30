-- Prove2me | Theorems.hex_66.hex_2a.Thm_Formalism_MainNotions_product_zeroth_first_parts_Prov_loc_even
-- name    : Formalism.MainNotions.product_zeroth_first_parts.Prov.loc_even
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:08:02.084119+00:00
-- url     : https://prove2.me/theorems/662a9f54-7398-5fb5-8e09-5a5745311c77
-- title:
--   Prov: loc even
-- statement:
--   The Prov construction uses the loc even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L320-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L320-L323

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

theorem Formalism.MainNotions.product_zeroth_first_parts.Prov.loc_even {D : Formalism.BasicNotions.D7} (X : Prov D) (i : D.jet.Sit) : Even ((X.loc i).N0 * (X.loc i).N1) := by sorry
