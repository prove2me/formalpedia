-- Prove2me | Theorems.hex_6d.hex_ba.Thm_Formalism_IndefR_Seed_FrmP_hform_coord
-- name    : Formalism.IndefR.Seed.FrmP.hform_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:41:13.996766+00:00
-- url     : https://prove2.me/theorems/6dba5697-717a-595b-a1f3-7bb7cda1d072
-- title:
--   Frm P: hform coord
-- statement:
--   The Frm P construction uses the hform coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/SelfDualFramesExistOfDiagonal.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/SelfDualFramesExistOfDiagonal.lean#L28-L36

import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Theorems.hex_e4.hex_46.Thm_Formalism_L2_Col_GSD_Iso_hform_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Seed.FrmP.hform_coord (V : HSp D) (x y : Fin V.rank → D.host.E) :
    Formalism.UG.hform (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram x y = V.hT (coordMap V x) (coordMap V y) := by sorry
