-- Prove2me | Theorems.hex_4d.hex_a6.Thm_GlobalTheory_KZ_AutoPin_norm_coeff_trunc_le
-- name    : GlobalTheory.KZ.AutoPin.norm_coeff_trunc_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:55:02.303489+00:00
-- url     : https://prove2.me/theorems/4da63484-9e6e-516e-9b74-fec200b1eabe
-- title:
--   Auto Pin: norm coeff trunc le
-- statement:
--   The Auto Pin construction uses the norm coeff trunc le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L49-L54

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_cc.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A0_trunc
import Theorems.hex_bf.hex_98.Thm_Formalism_MainNotions_PlaneGram_Slope_trunc
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff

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

theorem GlobalTheory.KZ.AutoPin.norm_coeff_trunc_le {l : ℕ} [Fact l.Prime] (P : PowerSeries (Qbar l)) (N : ℕ) (hP : ∀ n, ‖P.coeff n‖ ≤ 1) (n : ℕ) :
    ‖(PowerSeries.trunc N P).coeff n‖ ≤ 1 := by sorry
