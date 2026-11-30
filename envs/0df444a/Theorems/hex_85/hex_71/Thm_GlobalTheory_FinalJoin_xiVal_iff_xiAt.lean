-- Prove2me | Theorems.hex_85.hex_71.Thm_GlobalTheory_FinalJoin_xiVal_iff_xiAt
-- name    : GlobalTheory.FinalJoin.xiVal_iff_xiAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:28:57.644182+00:00
-- url     : https://prove2.me/theorems/857171b4-daee-53ff-b5f4-414d204b19ab
-- title:
--   Final Join: xi Val iff xi At
-- statement:
--   The Final Join construction uses the xi Val iff xi At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/XiValIffXiAt.lean#L73-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/XiValIffXiAt.lean#L73-L73

import Mathlib
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinalJoin
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.FinalJoin.xiVal_iff_xiAt (T : Full D) (j n : ℕ) : T.XiVal j n ↔ XiAt T.J j (T.dδ j n) T.xi := by sorry
