-- Prove2me | Theorems.hex_79.hex_a2.Thm_Formalism_IndefR_Seed_FrmC_hneg_of
-- name    : Formalism.IndefR.Seed.FrmC.hneg_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:25:43.705141+00:00
-- url     : https://prove2.me/theorems/79a208fb-a38e-5399-be2a-6c0f542069c9
-- title:
--   Frm C: hneg of
-- statement:
--   The Frm C construction uses the hneg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L682-L686
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L682-L686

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

theorem Formalism.IndefR.Seed.FrmC.hneg_of (D : D7) (j : ℕ) (hj : j < D.R.m) (n : ℕ) (x : Fin n) :
    decide (D.R.rankY j - (D.R.m - j) / 2 ≤ (x : ℕ)) = decide (D.R.N j + (D.R.m - 1 - j) / 2 ≤ (x : ℕ)) := by sorry
