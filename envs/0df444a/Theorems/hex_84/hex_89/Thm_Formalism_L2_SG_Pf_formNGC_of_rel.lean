-- Prove2me | Theorems.hex_84.hex_89.Thm_Formalism_L2_SG_Pf_formNGC_of_rel
-- name    : Formalism.L2.SG.Pf.formNGC_of_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:47:23.849773+00:00
-- url     : https://prove2.me/theorems/8489fff8-6b0a-5a74-b881-975812caaaef
-- title:
--   Pf: form NGC of rel
-- statement:
--   The Pf construction uses the form NGC of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FormRel.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FormRel.lean#L32-L38

import Mathlib
import Definitions.hex_90.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqVanish
import Definitions.hex_9d.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormRel
import Theorems.hex_42.hex_ae.Thm_Formalism_L2_SG_NGVanish_formNGC_of_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.FormRel

theorem Formalism.L2.SG.Pf.formNGC_of_rel (h : FormRelC) : Formalism.L2.SG.NGVanish.FormNGC := by sorry
