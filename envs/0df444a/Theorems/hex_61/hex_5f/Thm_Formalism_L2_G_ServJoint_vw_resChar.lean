-- Prove2me | Theorems.hex_61.hex_5f.Thm_Formalism_L2_G_ServJoint_vw_resChar
-- name    : Formalism.L2.G.ServJoint.vw_resChar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:46.949453+00:00
-- url     : https://prove2.me/theorems/615fa04c-3c4b-5cf3-8d9c-aab3953fda82
-- title:
--   Serv Joint: vw res Char
-- statement:
--   The Serv Joint construction uses the vw res Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/VwResChar.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/VwResChar.lean#L11-L17

import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Theorems.hex_e4.hex_18.Thm_Formalism_L2_G_ServJoint_VGeq_vw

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

theorem Formalism.L2.G.ServJoint.vw_resChar (D : D7) (w : D.what₂.places.Pl) :
    Formalism.DivisionValues.vw (D.plEq w) ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) = (D.what₂.places.ramIdx w : ℤ) := by sorry
