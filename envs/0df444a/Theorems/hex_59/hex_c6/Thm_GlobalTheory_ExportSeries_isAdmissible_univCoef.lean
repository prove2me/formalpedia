-- Prove2me | Theorems.hex_59.hex_c6.Thm_GlobalTheory_ExportSeries_isAdmissible_univCoef
-- name    : GlobalTheory.ExportSeries.isAdmissible_univCoef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:08.901046+00:00
-- url     : https://prove2.me/theorems/59c643ca-9a16-5707-aafe-4ca0e298a293
-- title:
--   Export Series: is Admissible univ Coef
-- statement:
--   The Export Series construction uses the is Admissible univ Coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivOfNotLinearIndependent.lean#L191-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivOfNotLinearIndependent.lean#L191-L217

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
variable {k : Type} [Field k] {r n : ℕ}
variable [Finite k] {C : Type} [AddCommGroup C]

theorem GlobalTheory.ExportSeries.isAdmissible_univCoef (β : DetBases k r n) (κ : kˣ →* Multiplicative C) : IsAdmissible κ (univCoef β κ) := by sorry
