-- Prove2me | Theorems.hex_72.hex_47.Thm_Formalism_MainNotions_WeightAlgebra_tieC_inhabited
-- name    : Formalism.MainNotions.WeightAlgebra.tieC_inhabited
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:15:28.019684+00:00
-- url     : https://prove2.me/theorems/72471612-83c3-5daf-a7d2-7f3ad5fbcfab
-- title:
--   Weight Algebra: tie C inhabited
-- statement:
--   The Weight Algebra construction uses the tie C inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightAlgebra.lean#L663-L665
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightAlgebra.lean#L663-L665

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] PJ.rF PJ.aF PJ.aFO PJ.stF
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}

theorem Formalism.MainNotions.WeightAlgebra.tieC_inhabited (CK CA CG Cf CW CL Cq C2 A2 : ℝ) (h : 12 ≤ A2) :
    TieC ⟨CG, 2, Cf, 2, CW, 2, CL, 4, 7⟩ ⟨CK, CA, C2, A2, C2, A2, 7⟩ 1 4 Cq 11 C2 A2 7 := by sorry
