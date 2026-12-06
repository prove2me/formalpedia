-- Prove2me | Theorems.hex_af.hex_e0.Thm_GlobalTheory_BigTop_Fun_RamSum_sum_log_absNorm_le
-- name    : GlobalTheory.BigTop.Fun.RamSum.sum_log_absNorm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:29:47.966354+00:00
-- url     : https://prove2.me/theorems/afe08636-8b75-54ec-b6f2-3b6272313e31
-- title:
--   Ram Sum: sum log abs Norm le
-- statement:
--   The Ram Sum construction uses the sum log abs Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedSumsSeventhEstimate.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedSumsSeventhEstimate.lean#L22-L35

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsSeventhEstimate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
noncomputable section
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.RamSum
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.BigTop.Fun.RamSum.sum_log_absNorm_le (S : Finset (HeightOneSpectrum (𝓞 F))) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ v ∈ S, (n : 𝓞 F) ∈ v.asIdeal) :
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ Module.finrank ℚ F * Real.log n := by sorry
