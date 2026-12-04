-- Prove2me | Theorems.hex_72.hex_09.Thm_Formalism_IndefR_Seed_FrmC_solve_pos
-- name    : Formalism.IndefR.Seed.FrmC.solve_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:25:55.277161+00:00
-- url     : https://prove2.me/theorems/720985e3-5112-5529-90d4-49f83100acdd
-- title:
--   Frm C: solve pos
-- statement:
--   The Frm C construction uses the solve pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L469-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L469-L477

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

theorem Formalism.IndefR.Seed.FrmC.solve_pos (h12 : l1 + l2 = 1) {i : ℕ} (hi : i < c / 2) (hsi : sc i ≠ 0) (hsc : sc (c - 1 - i) ≠ 0) :
    (fun r => l2 * (sc i)⁻¹ * colN k a c l1 l2 sc pz (k + i) r +
      (sc (c - 1 - i))⁻¹ * colN k a c l1 l2 sc pz (k + (c - 1 - i)) r) = svN (ixPos a i) 1 := by sorry
