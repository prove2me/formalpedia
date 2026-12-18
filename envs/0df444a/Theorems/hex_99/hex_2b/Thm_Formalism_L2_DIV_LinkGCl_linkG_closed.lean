-- Prove2me | Theorems.hex_99.hex_2b.Thm_Formalism_L2_DIV_LinkGCl_linkG_closed
-- name    : Formalism.L2.DIV.LinkGCl.linkG_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:07:55.613079+00:00
-- url     : https://prove2.me/theorems/992b0aef-62b2-5c83-84a6-f024ee67bbfe
-- title:
--   Link GCl: link G closed
-- statement:
--   The Link GCl construction uses the link G closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/AdmissibleClasses/LinkGCl.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/AdmissibleClasses/LinkGCl.lean#L17-L20

import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_AdmissibleClasses_LinkGCl
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d1.hex_94.Thm_Formalism_MainNotions_G_linkG_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LinkGCl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.L2.Top3
variable {eps : ℝ}

theorem Formalism.L2.DIV.LinkGCl.linkG_closed (𝒜 : FamClass) (sel : Formalism.L2.TSel 𝒜) : Closed (D3 3 𝒜) fun Fm _ => LinkG Fm := by sorry
