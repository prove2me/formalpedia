-- Prove2me | Theorems.hex_ae.hex_be.Thm_Formalism_L2_LayerTwoFamilyClass_c2sa
-- name    : Formalism.L2.LayerTwoFamilyClass.c2sa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:36.787959+00:00
-- url     : https://prove2.me/theorems/aebe9391-13b2-53fa-93c4-bda363f8ebe5
-- title:
--   Layer Two Family Class: c2sa
-- statement:
--   The Layer Two Family Class construction uses the c2sa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassRec.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassRec.lean#L49-L49

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_61.hex_14.Def_Formalism_LocalToGlobal_ClassSK
import Definitions.hex_57.hex_9e.Def_Formalism_LocalToGlobal_ClassSLinks
import Definitions.hex_6e.hex_cf.Def_Formalism_LocalToGlobal_ClassSR
import Definitions.hex_1a.hex_16.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPinMin
import Definitions.hex_23.hex_27.Def_Formalism_LocalToGlobal_RatioJoints_CharacterProductEqOne
import Definitions.hex_32.hex_8d.Def_Formalism_LocalToGlobal_UnitaryNorms_DatumS
import Definitions.hex_5d.hex_33.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilEq
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Theorems.hex_b8.hex_35.Thm_Formalism_L2_CMDatumFamilyClass_c2sa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2

theorem Formalism.L2.LayerTwoFamilyClass.c2sa {eps : ℝ} {Fm : FamP eps} (h : LayerTwoFamilyClass Fm) : LinkedFamiliesAligned Fm := by sorry
