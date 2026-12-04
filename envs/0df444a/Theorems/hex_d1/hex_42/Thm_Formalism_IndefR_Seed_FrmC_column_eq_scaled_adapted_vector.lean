-- Prove2me | Theorems.hex_d1.hex_42.Thm_Formalism_IndefR_Seed_FrmC_column_eq_scaled_adapted_vector
-- name    : Formalism.IndefR.Seed.FrmC.column_eq_scaled_adapted_vector
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:25:50.418544+00:00
-- url     : https://prove2.me/theorems/d142d5e3-8584-55c9-9a34-29afc744596d
-- title:
--   Frm C: column eq scaled adapted vector
-- statement:
--   The Frm C construction uses the column eq scaled adapted vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L446-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L446-L449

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
variable {E : Type} [Field E]
variable (k a c : ℕ) (l1 l2 : E) (sc : ℕ → E) (pz : E)

theorem Formalism.IndefR.Seed.FrmC.column_eq_scaled_adapted_vector {i : ℕ} (h : i < c) : colN k a c l1 l2 sc pz (k + i) = fun r => sc i * adaptedVectorOnIndices a c l1 l2 pz i r := by sorry
