-- Prove2me | Theorems.hex_7b.hex_b6.Thm_Formalism_IndefR_Seed_FrmC_xMat_mulVec_single
-- name    : Formalism.IndefR.Seed.FrmC.xMat_mulVec_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:26:07.768728+00:00
-- url     : https://prove2.me/theorems/7bb6c9a2-27c0-51b0-aa37-40f6c76d13ed
-- title:
--   Frm C: x Mat mul Vec single
-- statement:
--   The Frm C construction uses the x Mat mul Vec single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L862-L871
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L862-L871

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

theorem Formalism.IndefR.Seed.FrmC.xMat_mulVec_single {D : D7} {pz lam : D.host.E} (hF : DiagonalEntries D pz lam) (j b : ℕ) (hb : b < (D.sp.X j).rank)
    (r : Fin (D.sp.Y j).rank) :
    (xMat (D := D) j).mulVec (fun l => if (l : ℕ) = b then (1 : EAf D) else 0) r = eToEAf D (svN b 1 (r : ℕ)) := by sorry
