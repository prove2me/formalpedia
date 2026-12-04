-- Prove2me | Theorems.hex_73.hex_57.Thm_Formalism_IndefR_Seed_FrmC_rank_Yc
-- name    : Formalism.IndefR.Seed.FrmC.rank_Yc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:26:04.565922+00:00
-- url     : https://prove2.me/theorems/7357707b-c9d2-596a-8785-b35218a253a6
-- title:
--   Frm C: rank Yc
-- statement:
--   The Frm C construction uses the rank Yc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L802-L806
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L802-L806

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

theorem Formalism.IndefR.Seed.FrmC.rank_Yc {D : D7} {pz lam : D.host.E} (hF : DiagonalEntries D pz lam) (j : ℕ) (hj : j < D.R.m) :
    (Yc D j).rank = D.R.N j + (D.R.m - 1 - j) := by sorry
