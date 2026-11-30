-- Prove2me | Theorems.hex_8c.hex_0c.Thm_PositivityTheory_KB_MomentRationality_Cz_Red_norm_dd_apply
-- name    : PositivityTheory.KB.MomentRationality.Cz.Red.norm_dd_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:58.107112+00:00
-- url     : https://prove2.me/theorems/8c0c19db-9b65-45bd-a2ef-0b49e805993a
-- title:
--   Red: norm dd apply
-- statement:
--   The Red construction uses the norm dd apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/DdMemUnitary.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/DdMemUnitary.lean#L48-L50

import Mathlib
import Definitions.hex_5b.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_DdMemUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Red

theorem PositivityTheory.KB.MomentRationality.Cz.Red.norm_dd_apply {N : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (j : Fin N) :
    ‖(if (j : ℕ) = 0 then c else 1 : ℂ)‖ = 1 := by sorry
