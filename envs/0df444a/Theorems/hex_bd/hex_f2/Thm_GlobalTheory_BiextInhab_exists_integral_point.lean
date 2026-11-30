-- Prove2me | Theorems.hex_bd.hex_f2.Thm_GlobalTheory_BiextInhab_exists_integral_point
-- name    : GlobalTheory.BiextInhab.exists_integral_point
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:30:16.524901+00:00
-- url     : https://prove2.me/theorems/bdf2466b-dd0b-5fa1-a94d-fa045e83f94e
-- title:
--   Biext Inhab: exists integral point
-- statement:
--   The Biext Inhab construction uses the exists integral point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L408-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L408-L440

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
open GlobalTheory.ThStr Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]

theorem GlobalTheory.BiextInhab.exists_integral_point (a b : ZMod d → ℕ) (ha : ∀ s, a (s - 2) = a s) (hb : ∀ s, b (s - 2) = b s) :
    ∃ T : ZMod d → MvPowerSeries (Bool × ZMod d) ℂ_[l], (∀ s, constantCoeff (T s) = 0) ∧ (∀ s, T s ∈ serW l _) ∧
      ∀ s, subst T (laK ℂ_[l] l d s) = a s • laAt (fun r => (false, r)) s + b s • laAt (fun r => (true, r)) s := by sorry
