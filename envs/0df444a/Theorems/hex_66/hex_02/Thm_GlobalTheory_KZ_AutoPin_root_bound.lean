-- Prove2me | Theorems.hex_66.hex_02.Thm_GlobalTheory_KZ_AutoPin_root_bound
-- name    : GlobalTheory.KZ.AutoPin.root_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:53:06.146418+00:00
-- url     : https://prove2.me/theorems/66024382-70cc-5a4f-8776-004aa2881726
-- title:
--   Auto Pin: root bound
-- statement:
--   The Auto Pin construction uses the root bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L15-L33

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_5d.hex_e3.Thm_Formalism_FourierDecayAlt_P_DiagonalPointSigmaFinite_root_bound
import Theorems.hex_7c.hex_79.Thm_Formalism_LogVandermondeBounds_StandardLattice_root_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin

theorem GlobalTheory.KZ.AutoPin.root_bound (l : ℕ) [Fact l.Prime] (m : ℕ) (z : Qbar l) (hz : IsPrimitiveRoot z (l ^ m)) :
    ‖z - 1‖ ≤ 1 ∧ ‖(z - 1) ^ (l ^ m)‖ ≤ ‖((l : ℕ) : Qbar l)‖ := by sorry
