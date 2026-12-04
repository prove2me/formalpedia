-- Prove2me | Theorems.hex_62.hex_59.Thm_P2M_Formalism_L2_Forms_iX__injective_14a7a68ee663
-- name    : P2M_Formalism_L2_Forms_iX__injective_14a7a68ee663
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:09.244857+00:00
-- url     : https://prove2.me/theorems/62593093-0087-5a90-9506-475da9f6af5f
-- title:
--   P2 M Formalism L2 Forms i X  injective 14a7a68ee663: P2 M Formalism L2 Forms i X  injective 14a7a68ee663
-- statement:
--   The P2 M Formalism L2 Forms i X  injective 14a7a68ee663 construction uses the P2 M Formalism L2 Forms i X  injective 14a7a68ee663 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrUnit.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrUnit.lean#L46-L53

import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Matrix
variable (D : D7)

theorem P2M_Formalism_L2_Forms_iX__injective_14a7a68ee663 : letI := D.host.cmStar; Function.Injective D.sp.iX' := by sorry

alias «Formalism».«L2».«Forms».«iX'_injective» := P2M_Formalism_L2_Forms_iX__injective_14a7a68ee663
