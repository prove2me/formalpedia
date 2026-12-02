-- Prove2me | Theorems.hex_7c.hex_91.Thm_Formalism_L2_Forms_fcOf_ge
-- name    : Formalism.L2.Forms.fcOf_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:58:08.57141+00:00
-- url     : https://prove2.me/theorems/7c911a5b-c743-431a-9e4f-7af3a36b22d7
-- title:
--   Forms: fc Of ge
-- statement:
--   The Forms construction uses the fc Of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FormsTied.lean#L84-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FormsTied.lean#L84-L84

import Definitions.hex_d1.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_LastCoordinateUniformizerVectorSpansOrthogonalLi
import Definitions.hex_f3.hex_ee.Def_Formalism_LocalToGlobal_HermitianForms_TransportT
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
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
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7}

theorem Formalism.L2.Forms.fcOf_ge {R : Ranks} {i : ℕ} (h : R.m ≤ i + 1) : fcOf R i = R.k := by sorry
