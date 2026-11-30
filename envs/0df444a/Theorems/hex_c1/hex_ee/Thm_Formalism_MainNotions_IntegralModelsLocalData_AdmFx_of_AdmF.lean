-- Prove2me | Theorems.hex_c1.hex_ee.Thm_Formalism_MainNotions_IntegralModelsLocalData_AdmFx_of_AdmF
-- name    : Formalism.MainNotions.IntegralModelsLocalData.AdmFx_of_AdmF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:00:53.512139+00:00
-- url     : https://prove2.me/theorems/c1eeb86d-e7ba-5ff8-b9bf-7a9daa3f7a97
-- title:
--   Integral Models Local Data: Adm Fx of Adm F
-- statement:
--   The Integral Models Local Data construction uses the Adm Fx of Adm F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/IntegralModelsLocalData.lean#L154-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/IntegralModelsLocalData.lean#L154-L154

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralModelsLocalData
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts
variable (D : D7) (XD : DivX D) (X : Prov D XD)
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ∀ x (i : Fm.Ix x), Prov (Fm.D x i) (Fm.X x i))

theorem Formalism.MainNotions.IntegralModelsLocalData.AdmFx_of_AdmF (h : AdmF Fm XF) : AdmFx Fm (fun x _ i => XF x i) := by sorry
