-- Prove2me | Theorems.hex_61.hex_9d.Thm_GlobalTheory_HatNF_ld_cut_pow
-- name    : GlobalTheory.HatNF.ld_cut_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:04:08.747179+00:00
-- url     : https://prove2.me/theorems/619d0939-0daa-5ccd-9b3f-c1832f801046
-- title:
--   Hat NF: ld cut pow
-- statement:
--   The Hat NF construction uses the ld cut pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CutoffCompExpIteratedDerivBounded.lean#L70-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CutoffCompExpIteratedDerivBounded.lean#L70-L87

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_94.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CutoffCompExpIteratedDerivBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Filter Topology

theorem GlobalTheory.HatNF.ld_cut_pow : ∀ (χ : ℝ → ℝ) (e J : ℕ), C6.IsCut0 χ →
    (∀ ε : ℝ, 0 < ε → CutPow e fun y => χ (y / ε) * y ^ e) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ε x : ℝ, 0 < ε → 0 < x → ∀ j, j ≤ J →
        |LE.ld j (fun y => χ (y / ε) * y ^ e) x| ≤ C * x ^ e := by sorry
