-- Prove2me | Theorems.hex_6f.hex_43.Thm_Formalism_MainNotions_WeightAlgebra_theorem_zero_of_page_form
-- name    : Formalism.MainNotions.WeightAlgebra.theorem_zero_of_page_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:53:56.026949+00:00
-- url     : https://prove2.me/theorems/6f436337-448c-5e66-abf2-6210589a82bf
-- title:
--   Weight Algebra: theorem zero of page form
-- statement:
--   The Weight Algebra construction uses the theorem zero of page form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightAlgebra.lean#L704-L707
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightAlgebra.lean#L704-L707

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

theorem Formalism.MainNotions.WeightAlgebra.theorem_zero_of_page_form {large₂ : SizeData₂ D} {X : Prov D B P} {H : KHyp} {C2 A2 CR CT : ℝ} (hp : PageAt large₂ C2 A2)
    (h : RankScaledBoundOfParametersCondition large₂ X H C2 A2 CR CT) : Conclusion1 large₂ X H C2 A2 CR CT := by sorry
