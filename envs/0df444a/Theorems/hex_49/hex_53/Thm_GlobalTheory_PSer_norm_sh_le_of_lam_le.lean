-- Prove2me | Theorems.hex_49.hex_53.Thm_GlobalTheory_PSer_norm_sh_le_of_lam_le
-- name    : GlobalTheory.PSer.norm_sh_le_of_lam_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:55.491486+00:00
-- url     : https://prove2.me/theorems/49535fe7-ca6a-5d31-8510-12f8e9660ff3
-- title:
--   PSer: norm sh le of lam le
-- statement:
--   The PSer construction uses the norm sh le of lam le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormTiltUntiltLeOfFrobeniusSeriesSizeLe.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormTiltUntiltLeOfFrobeniusSeriesSizeLe.lean#L13-L40

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_6b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormHasSumEqOfDominantStatement
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesRadiusSizeLawsStatement
import Definitions.hex_10.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobeniusStatement
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltFrobeniusIntegerPowerLawsStatement
import Definitions.hex_96.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueMaxTermUntiltFrobeniusSeriesStatement
import Definitions.hex_68.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormTiltUntiltLeOfFrobeniusSeriesSizeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.norm_sh_le_of_lam_le : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (ρ : ℝ) (x : Fl l), 2 ≤ h → 0 ≤ ρ → ρ < 1 → ‖sh x‖ < 1 → (∀ j : ℕ, j < 2 → ‖lam h j x‖ ≤ gam l h j ρ) → ‖sh x‖ ≤ ρ := by sorry
