-- Prove2me | Theorems.hex_98.hex_fe.Thm_Formalism_MainNotions_product_zeroth_first_parts_ErrorExponentStatement_of_AdmF
-- name    : Formalism.MainNotions.product_zeroth_first_parts.ErrorExponentStatement.of_AdmF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:22:18.919433+00:00
-- url     : https://prove2.me/theorems/98fe7952-9ca5-436e-afdb-2f53f6a46a09
-- title:
--   Error Exponent Statement: of Adm F
-- statement:
--   The Error Exponent Statement construction uses the of Adm F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L381-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean#L381-L389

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm)

theorem Formalism.MainNotions.product_zeroth_first_parts.ErrorExponentStatement.of_AdmF {Fm : Formalism.MainNotions.FamP eps} {XF : ProvF Fm} {C : ℝ} (h : ErrorExponentStatement Fm XF C) (hadm : AdmF Fm XF) :
    Conclusion1Family Fm XF C ∧ Conclusion2Family Fm XF C ∧ Conclusion3Family Fm XF C ∧ Conclusion4 := by sorry
