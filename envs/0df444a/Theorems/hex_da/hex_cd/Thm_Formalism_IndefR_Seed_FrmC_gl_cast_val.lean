-- Prove2me | Theorems.hex_da.hex_cd.Thm_Formalism_IndefR_Seed_FrmC_gl_cast_val
-- name    : Formalism.IndefR.Seed.FrmC.gl_cast_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:25:51.64682+00:00
-- url     : https://prove2.me/theorems/dacd91f8-c890-5a0e-a5ef-28471ed76f80
-- title:
--   Frm C: gl cast val
-- statement:
--   The Frm C construction uses the gl cast val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L632-L637
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L632-L637

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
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
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Seed.FrmC.gl_cast_val {D : D7} (j j' : ℕ) (hj : j' = j) (g : GL (Fin (D.sp.Y j').rank) (EAf D))
    (hT : GL (Fin (D.sp.Y j').rank) (EAf D) = GL (Fin (D.sp.Y j).rank) (EAf D)) (r c : Fin (D.sp.Y j).rank) :
    (hT ▸ g : GL (Fin (D.sp.Y j).rank) (EAf D)).val r c =
      g.val ⟨r.val, by subst hj; exact r.isLt⟩ ⟨c.val, by subst hj; exact c.isLt⟩ := by sorry
