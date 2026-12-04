-- Prove2me | Theorems.hex_61.hex_17.Thm_Formalism_IndefR_Seed_FrmC_raw_ef
-- name    : Formalism.IndefR.Seed.FrmC.raw_ef
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:25:34.374833+00:00
-- url     : https://prove2.me/theorems/6117dddc-0d04-5d0e-a88e-515d03f05691
-- title:
--   Frm C: raw ef
-- statement:
--   The Frm C construction uses the raw ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L116-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L116-L126

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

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
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (n a c : ℕ) (neg : Fin n → Bool) (hn : n = a + c) (hneg : ∀ x : Fin n, neg x = decide (a + c / 2 ≤ (x : ℕ)))
include hn hneg

theorem Formalism.IndefR.Seed.FrmC.raw_ef (lam : E) (hlam : lam + star lam = 1) {i l : ℕ} (hi : i < c / 2) (hl : l < c / 2) :
    Examples₂.diagForm n neg (rawE (E := E) n a c i) (rawEv n a c lam l) = if i = l then 1 else 0 := by sorry
