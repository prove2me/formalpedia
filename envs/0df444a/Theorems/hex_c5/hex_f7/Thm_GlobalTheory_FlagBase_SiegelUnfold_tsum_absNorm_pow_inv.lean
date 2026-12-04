-- Prove2me | Theorems.hex_c5.hex_f7.Thm_GlobalTheory_FlagBase_SiegelUnfold_tsum_absNorm_pow_inv
-- name    : GlobalTheory.FlagBase.SiegelUnfold.tsum_absNorm_pow_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:07:05.334857+00:00
-- url     : https://prove2.me/theorems/c5f7d661-2df1-5935-a240-04a0bfd2b217
-- title:
--   Siegel Unfold: tsum abs Norm pow inv
-- statement:
--   The Siegel Unfold construction uses the tsum abs Norm pow inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanSumNonzeroUnfold.lean#L49-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanSumNonzeroUnfold.lean#L49-L72

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbitsStatement
import Definitions.hex_12.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSinglePairOrbitContributionStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanSumNonzeroUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.SiegelUnfold

theorem GlobalTheory.FlagBase.SiegelUnfold.tsum_absNorm_pow_inv (K : Type) [Field K] [NumberField K] {l : ℕ} (hl : 2 ≤ l) :
    ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥}, ENNReal.ofReal (((Ideal.absNorm 𝔞.1 : ℝ) ^ l)⁻¹) =
      ENNReal.ofReal (zetaE K l) := by sorry
