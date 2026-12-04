-- Prove2me | Theorems.hex_90.hex_7a.Thm_Formalism_IndefR_Seed_FrmC_adapted_vector_dual_index
-- name    : Formalism.IndefR.Seed.FrmC.adapted_vector_dual_index
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:26:19.912771+00:00
-- url     : https://prove2.me/theorems/907a4a01-e860-5b1f-9395-358b2fcb5e58
-- title:
--   Frm C: adapted vector dual index
-- statement:
--   The Frm C construction uses the adapted vector dual index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L462-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L462-L467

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

theorem Formalism.IndefR.Seed.FrmC.adapted_vector_dual_index {i : ℕ} (h : i < c / 2) : adaptedVectorOnIndices a c l1 l2 pz (c - 1 - i) = evN a c l1 l2 i := by sorry
