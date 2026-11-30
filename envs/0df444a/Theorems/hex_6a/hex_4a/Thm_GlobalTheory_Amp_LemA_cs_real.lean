-- Prove2me | Theorems.hex_6a.hex_4a.Thm_GlobalTheory_Amp_LemA_cs_real
-- name    : GlobalTheory.Amp.LemA.cs_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:15:16.072949+00:00
-- url     : https://prove2.me/theorems/6a4a26c5-ee3d-5c42-803c-0bda390b4bb5
-- title:
--   Lem A: cs real
-- statement:
--   The Lem A construction uses the cs real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberMulTopMinorNormLeTwoPow.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberMulTopMinorNormLeTwoPow.lean#L46-L58

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LemA
variable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}

theorem GlobalTheory.Amp.LemA.cs_real (A B : ℝ) (c : ℂ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ s : ℝ, 0 ≤ A ^ 2 + 2 * s * ‖c‖ ^ 2 + s ^ 2 * ‖c‖ ^ 2 * B ^ 2) : ‖c‖ ≤ A * B := by sorry
