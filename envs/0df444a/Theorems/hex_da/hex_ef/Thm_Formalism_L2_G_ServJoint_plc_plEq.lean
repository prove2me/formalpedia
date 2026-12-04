-- Prove2me | Theorems.hex_da.hex_ef.Thm_Formalism_L2_G_ServJoint_plc_plEq
-- name    : Formalism.L2.G.ServJoint.plc_plEq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:57:22.115152+00:00
-- url     : https://prove2.me/theorems/daef6bc6-293d-51dd-b91f-ab26d4ea43e1
-- title:
--   Serv Joint: plc pl Eq
-- statement:
--   The Serv Joint construction uses the plc pl Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/VwResChar.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/VwResChar.lean#L19-L24

import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint

theorem Formalism.L2.G.ServJoint.plc_plEq (D : D7) (w : D.what₂.places.Pl) : Formalism.EigenvalueLevelCeiling.plc (D.plEq w) = D.what₂.places.resChar w := by sorry
