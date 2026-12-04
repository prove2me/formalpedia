-- Prove2me | Theorems.hex_68.hex_8e.Thm_Formalism_IndefR_Seed_FrmC_val_nat_eq_one
-- name    : Formalism.IndefR.Seed.FrmC.val_nat_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:26:11.036471+00:00
-- url     : https://prove2.me/theorems/688ef509-c667-53c2-b2da-06f9ceee9a94
-- title:
--   Frm C: val nat eq one
-- statement:
--   The Frm C construction uses the val nat eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L776-L780
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L776-L780

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_5c.hex_83.Thm_P2M_Formalism_BasicNotions_Examples__Tame_val_nat_eq_one_5b47ed1a4a71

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
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.IndefR.Seed.FrmC.val_nat_eq_one (PP : HeightOneSpectrum (𝓞 E)) (p : ℕ) (h : ((p : ℕ) : 𝓞 E) ∉ PP.asIdeal) :
    PP.valuation E (p : E) = 1 := by sorry
