-- Prove2me | Theorems.hex_98.hex_02.Thm_Formalism_MainNotions_DIV_one_le_b
-- name    : Formalism.MainNotions.DIV.one_le_b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:16:40.533041+00:00
-- url     : https://prove2.me/theorems/980291b7-203a-557f-89a3-a61d621beca3
-- title:
--   DIV: one le b
-- statement:
--   The DIV construction uses the one le b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/DivisionAdmissibleFamilyOfData.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/DivisionAdmissibleFamilyOfData.lean#L22-L24

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.DIV.one_le_b : 1 ≤ L.sc.b := by sorry
