-- Prove2me | Theorems.hex_c4.hex_74.Thm_GlobalTheory_SchrPairing_continuous_pair
-- name    : GlobalTheory.SchrPairing.continuous_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:26:11.257805+00:00
-- url     : https://prove2.me/theorems/c4744a9e-0880-5625-8bb1-669cee5876e2
-- title:
--   Schr Pairing: continuous pair
-- statement:
--   The Schr Pairing construction uses the continuous pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerActionContinuous.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerActionContinuous.lean#L22-L24

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Definitions.hex_b3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerActionContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchrPairing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.SchrPairing.continuous_pair {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P) :
    Continuous fun x : V × V => P x.1 x.2 := by sorry
