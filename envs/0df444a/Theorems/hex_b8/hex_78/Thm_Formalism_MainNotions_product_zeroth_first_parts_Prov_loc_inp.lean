-- Prove2me | Theorems.hex_b8.hex_78.Thm_Formalism_MainNotions_product_zeroth_first_parts_Prov_loc_inp
-- name    : Formalism.MainNotions.product_zeroth_first_parts.Prov.loc_inp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:17:19.540052+00:00
-- url     : https://prove2.me/theorems/b878d5bd-5bce-5c11-87cd-7b49057adffe
-- title:
--   Prov: loc inp
-- statement:
--   The Prov construction uses the loc inp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L330-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L330-L330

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

theorem Formalism.MainNotions.product_zeroth_first_parts.Prov.loc_inp {D : Formalism.BasicNotions.D7} (X : Prov D) (i : D.jet.Sit) : (X.loc i).Inp := by sorry
