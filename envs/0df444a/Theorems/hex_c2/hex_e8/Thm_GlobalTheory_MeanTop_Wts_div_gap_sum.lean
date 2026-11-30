-- Prove2me | Theorems.hex_c2.hex_e8.Thm_GlobalTheory_MeanTop_Wts_div_gap_sum
-- name    : GlobalTheory.MeanTop.Wts.div_gap_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:46:23.1825+00:00
-- url     : https://prove2.me/theorems/c2e80bb6-940d-5f41-a9b4-8136ecde5ccb
-- title:
--   Wts: div gap sum
-- statement:
--   The Wts construction uses the div gap sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedWeightEntriesSignsSizes.lean#L29-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedWeightEntriesSignsSizes.lean#L29-L45

import Mathlib
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_b2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightEntriesSignsSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField GlobalTheory.MeanTop
open GlobalTheory GlobalTheory.MeanTop GlobalTheory.MeanTop.Wts
variable {ι : Type} {N : ℕ} (W : Wts ι N)

theorem GlobalTheory.MeanTop.Wts.div_gap_sum (h : W.Hyp) (hd : W.IsDiv) (τ : ι) (n : ℕ) : ∀ a b : Fin N, (b : ℕ) = a + n →
    0 ≤ W.u1 τ a - W.u1 τ b ∧
      ((W.T : ℤ) + W.Dd + 1) * (W.u1 τ a - W.u1 τ b) ≤ W.u τ a - W.u τ b + 2 * n := by sorry
