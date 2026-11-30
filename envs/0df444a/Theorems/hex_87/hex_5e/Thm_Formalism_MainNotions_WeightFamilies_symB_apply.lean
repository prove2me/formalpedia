-- Prove2me | Theorems.hex_87.hex_5e.Thm_Formalism_MainNotions_WeightFamilies_symB_apply
-- name    : Formalism.MainNotions.WeightFamilies.symB_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:57:51.897573+00:00
-- url     : https://prove2.me/theorems/875e45a4-e8ee-50a5-af7b-eed5c18d5a06
-- title:
--   Weight Families: sym B apply
-- statement:
--   The Weight Families construction uses the sym B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightFamilies.lean#L171-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightFamilies.lean#L171-L172

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightFamilies
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped ComplexOrder
variable (D : D7) {n : ℕ}

theorem Formalism.MainNotions.WeightFamilies.symB_apply (X : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (b : BForm D n) (x y : X) :
    (symB D X b : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) x y = Bv D b x y := by sorry
