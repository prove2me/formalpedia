-- Prove2me | Theorems.hex_c8.hex_94.Thm_GlobalTheory_T_mahlerJetCoefficient_mul
-- name    : GlobalTheory.T.mahlerJetCoefficient_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:02:02.129484+00:00
-- url     : https://prove2.me/theorems/c8942cb8-7545-48eb-93c9-a228717bc39b
-- title:
--   T: mahler Jet Coefficient mul
-- statement:
--   The T construction uses the mahler Jet Coefficient mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_e0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mahlerJetCoefficient_mul : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (κ : Type) [Fintype κ] [DecidableEq κ] (v : κ → V) (F G : V → ℂ), ContDiff ℂ ⊤ F → ContDiff ℂ ⊤ G → ∀ n : κ → ℕ, mahler v (fun z => F z * G z) n = ∑ k ∈ Fintype.piFinset (fun i => Finset.range (n i + 1)), mahler v F k * mahler v G (fun i => n i - k i) := by sorry
