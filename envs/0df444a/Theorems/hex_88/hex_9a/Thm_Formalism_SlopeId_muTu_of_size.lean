-- Prove2me | Theorems.hex_88.hex_9a.Thm_Formalism_SlopeId_muTu_of_size
-- name    : Formalism.SlopeId.muTu_of_size
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:25:33.811121+00:00
-- url     : https://prove2.me/theorems/889a2135-de56-56a2-b157-1c144ad66b36
-- title:
--   Slope Id: mu Tu of size
-- statement:
--   The Slope Id construction uses the mu Tu of size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/LinkedMeasures/SlopeId.lean#L14-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/LinkedMeasures/SlopeId.lean#L14-L39

import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_c6.hex_50.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeWire
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Definitions.hex_29.hex_c4.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_LinkedMeasures_SlopeId
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.SlopeId
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory

theorem Formalism.SlopeId.muTu_of_size {eps : ℝ} (Fm : FamP eps) (h : Formalism.MainNotions.TuSize Fm) : J.MuTu Fm := by sorry
