-- Prove2me | Theorems.hex_9a.hex_40.Thm_PositivityTheory_KB_MomentRationality_Cz_Red_units_fin
-- name    : PositivityTheory.KB.MomentRationality.Cz.Red.units_fin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:59.090291+00:00
-- url     : https://prove2.me/theorems/9a4072b7-2304-5dbd-9284-a145d4cb975c
-- title:
--   Red: units fin
-- statement:
--   The Red construction uses the units fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/DdMemUnitary.lean#L75-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/DdMemUnitary.lean#L75-L95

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
open NumberField

theorem PositivityTheory.KB.MomentRationality.Cz.Red.units_fin {L : Type*} [Field L] [NumberField L] (N : ℕ) (hN : 0 < N) :
    ∃ S : Finset (𝓞 L)ˣ, ∀ u : (𝓞 L)ˣ, ∃ v : (𝓞 L)ˣ, ∃ u0 ∈ S, u = v ^ N * u0 := by sorry
