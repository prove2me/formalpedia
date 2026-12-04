-- Prove2me | Theorems.hex_8b.hex_9e.Thm_Formalism_IndefR_Seed_FrmC_of_mulVec_single
-- name    : Formalism.IndefR.Seed.FrmC.of_mulVec_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:25:32.071535+00:00
-- url     : https://prove2.me/theorems/8b9e1ebe-6c94-5916-a18f-bdb7ab36196e
-- title:
--   Frm C: of mul Vec single
-- statement:
--   The Frm C construction uses the of mul Vec single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L515-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L515-L519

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
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.IndefR.Seed.FrmC.of_mulVec_single {n : ℕ} (f : ℕ → ℕ → E) (p : Fin n) (x : E) :
    (Matrix.of fun (r : Fin n) (cc : Fin n) => f (cc : ℕ) (r : ℕ)).mulVec (Pi.single p x) =
      fun r : Fin n => f (p : ℕ) (r : ℕ) * x := by sorry
