-- Prove2me | Theorems.hex_8e.hex_21.Thm_GlobalTheory_ExportSeries_topL_mul
-- name    : GlobalTheory.ExportSeries.topL_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:07:18.467825+00:00
-- url     : https://prove2.me/theorems/8e2124eb-d021-5220-bc6f-170085513302
-- title:
--   Export Series: top L mul
-- statement:
--   The Export Series construction uses the top L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivOfNotLinearIndependent.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivOfNotLinearIndependent.lean#L31-L35

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.ExportSeries
variable {k R : Type} [CommRing k] [CommRing R] {r n : ℕ}

theorem GlobalTheory.ExportSeries.topL_mul (hr : r ≤ n) (g : Matrix (Fin r) (Fin r) k) (y : Matrix (Fin r) (Fin n) k) :
    topL r (g * y) = g * topL r y := by sorry
