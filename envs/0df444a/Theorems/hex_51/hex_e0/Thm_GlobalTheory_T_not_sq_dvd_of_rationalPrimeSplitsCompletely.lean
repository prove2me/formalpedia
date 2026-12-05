-- Prove2me | Theorems.hex_51.hex_e0.Thm_GlobalTheory_T_not_sq_dvd_of_rationalPrimeSplitsCompletely
-- name    : GlobalTheory.T.not_sq_dvd_of_rationalPrimeSplitsCompletely
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:36:34.213906+00:00
-- url     : https://prove2.me/theorems/51e0730c-3a4f-5685-8b78-5d2286b7b891
-- title:
--   T: not sq dvd of rational Prime Splits Completely
-- statement:
--   The T construction uses the not sq dvd of rational Prime Splits Completely property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NotSqDvdOfRationalPrimeSplitsCompletelyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NotSqDvdOfRationalPrimeSplitsCompletelyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotSqDvdOfRationalPrimeSplitsCompletely
import Mathlib
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFacts
import Definitions.hex_16.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotSqDvdOfRationalPrimeSplitsCompletelyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.not_sq_dvd_of_rationalPrimeSplitsCompletely : ∀ (E : Type) [Field E] [NumberField E] (T : ℕ), T.Prime → GlobalTheory.St.G.SplitsIn E T → ∀ w : HeightOneSpectrum (𝓞 E), (T : 𝓞 E) ∈ w.asIdeal → ¬ w.asIdeal ^ 2 ∣ Ideal.span {(T : 𝓞 E)} := by sorry
