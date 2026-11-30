-- Prove2me | Theorems.hex_63.hex_d3.Thm_PositivityTheory_KB_MomentRationality_Cz_Red_star_dd
-- name    : PositivityTheory.KB.MomentRationality.Cz.Red.star_dd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:28:22.078125+00:00
-- url     : https://prove2.me/theorems/63d3090a-f97d-4044-89a7-4b076d87b133
-- title:
--   Red: star dd
-- statement:
--   The Red construction uses the star dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/DdMemUnitary.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/DdMemUnitary.lean#L37-L43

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

theorem PositivityTheory.KB.MomentRationality.Cz.Red.star_dd (N : ℕ) (c : ℂ) : star (dd N c) = dd N (star c) := by sorry
