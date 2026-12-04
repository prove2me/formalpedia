-- Prove2me | Theorems.hex_c6.hex_b0.Thm_Formalism_IndefR_Seed_FrmC_mulVec_two
-- name    : Formalism.IndefR.Seed.FrmC.mulVec_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:25:48.555971+00:00
-- url     : https://prove2.me/theorems/c6b036b8-15f9-531a-b726-f18656a2da03
-- title:
--   Frm C: mul Vec two
-- statement:
--   The Frm C construction uses the mul Vec two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L524-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L524-L530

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

theorem Formalism.IndefR.Seed.FrmC.mulVec_two {m : ℕ} (f : ℕ → ℕ → E) (p q : Fin m) (x y : E) :
    (Matrix.of fun (r : Fin m) (cc : Fin m) => f (cc : ℕ) (r : ℕ)).mulVec (Pi.single p x + Pi.single q y) =
      fun r : Fin m => x * f (p : ℕ) (r : ℕ) + y * f (q : ℕ) (r : ℕ) := by sorry
