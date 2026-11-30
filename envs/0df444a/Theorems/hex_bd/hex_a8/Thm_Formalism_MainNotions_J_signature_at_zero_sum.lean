-- Prove2me | Theorems.hex_bd.hex_a8.Thm_Formalism_MainNotions_J_signature_at_zero_sum
-- name    : Formalism.MainNotions.J.signature_at_zero_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:10:20.600226+00:00
-- url     : https://prove2.me/theorems/bda86f72-dc45-5858-b5f8-d038f19e9045
-- title:
--   J: signature at zero sum
-- statement:
--   The J construction uses the signature at zero sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLe.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLe.lean#L29-L33

import Mathlib
import Definitions.hex_7d.hex_13.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLb
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.HermitianLatticesTheory Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.J.signature_at_zero_sum (R : Ranks) : (sigYD R 0).1 + (sigYD R 0).2 = R.r := by sorry
