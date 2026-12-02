-- Prove2me | Theorems.hex_c7.hex_fe.Thm_Formalism_L2_Forms_ColsTiedSym_joint0
-- name    : Formalism.L2.Forms.ColsTiedSym.joint0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:45:42.619627+00:00
-- url     : https://prove2.me/theorems/c7fe3a24-96d9-5c89-b28a-38b9a5cb61de
-- title:
--   Cols Tied Sym: joint0
-- statement:
--   The Cols Tied Sym construction uses the joint0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/Joint0.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/Joint0.lean#L29-L30

import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Forms.ColsTiedSym.joint0 {D : D7} (C : ColsTiedSym D) (u : D.what₂.Word) :
    Joint0 C.herm.base.lev0 u (C.forms u).to0 := by sorry
