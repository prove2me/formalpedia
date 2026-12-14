-- Prove2me | Theorems.hex_bd.hex_6e.Thm_Formalism_L2_G_stdSubF_of_tied
-- name    : Formalism.L2.G.stdSubF_of_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:44:42.189457+00:00
-- url     : https://prove2.me/theorems/bd6e39de-ed35-5a33-9457-0b2d3f7c9114
-- title:
--   G: std Sub F of tied
-- statement:
--   The G construction uses the std Sub F of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LinkGConcreteNoKer.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LinkGConcreteNoKer.lean#L13-L18

import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_9b.hex_6f.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleFamilyNoKernel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_4f.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_LinkGConcreteNoKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.G.stdSubF_of_tied {eps : ℝ} (Fm : FamP eps) (h : GroupCompatibilityFamily Fm) : Ev Fm fun x i => Joints.StdSubAt (Fm.D x i) := by sorry
