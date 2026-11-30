-- Prove2me | Theorems.hex_a0.hex_e6.Thm_GlobalTheory_RadCov_SkewUnit_exists_skew_norm_coprime
-- name    : GlobalTheory.RadCov.SkewUnit.exists_skew_norm_coprime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:32.368441+00:00
-- url     : https://prove2.me/theorems/a0e6453f-e0db-55ec-a070-2c932a8c9c42
-- title:
--   Skew Unit: exists skew norm coprime
-- statement:
--   The Skew Unit construction uses the exists skew norm coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSkewIntegerNormCoprimePrime.lean#L59-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSkewIntegerNormCoprimePrime.lean#L59-L79

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_df.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewIntegerNormCoprimePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.RadCov GlobalTheory.RadCov.SkewUnit

theorem GlobalTheory.RadCov.SkewUnit.exists_skew_norm_coprime : ∀ (E : Type) [Field E] [NumberField E] [StarRing E], Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ (ι : Type) [Fintype ι] (φ : ι → E →+* ℂ), Function.Bijective (fun v => InfinitePlace.mk (φ v)) → ∀ p : ℕ, p.Prime → ∃ (δ : 𝓞 E) (N : ℕ), star (δ : E) = -(δ : E) ∧ ¬ p ∣ N ∧ ∏ v, ‖φ v (δ : E)‖ ^ 2 = N := by sorry
