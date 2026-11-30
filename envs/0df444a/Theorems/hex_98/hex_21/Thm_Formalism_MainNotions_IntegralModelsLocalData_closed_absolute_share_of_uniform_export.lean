-- Prove2me | Theorems.hex_98.hex_21.Thm_Formalism_MainNotions_IntegralModelsLocalData_closed_absolute_share_of_uniform_export
-- name    : Formalism.MainNotions.IntegralModelsLocalData.closed_absolute_share_of_uniform_export
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:00:54.097645+00:00
-- url     : https://prove2.me/theorems/9821f856-9a9c-5621-ae80-28565c912fab
-- title:
--   Integral Models Local Data: closed absolute share of uniform export
-- statement:
--   The Integral Models Local Data construction uses the closed absolute share of uniform export property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/IntegralModelsLocalData.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/IntegralModelsLocalData.lean#L140-L142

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

theorem Formalism.MainNotions.IntegralModelsLocalData.closed_absolute_share_of_uniform_export {𝒪 : ObjClass} (h : UniformExportStatement 𝒪) (𝒞 : Formalism.MainNotions.FamClass) : ClosedAbsoluteShare 𝒞 𝒪 := by sorry
