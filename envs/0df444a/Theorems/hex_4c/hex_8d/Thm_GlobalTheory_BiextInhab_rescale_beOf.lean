-- Prove2me | Theorems.hex_4c.hex_8d.Thm_GlobalTheory_BiextInhab_rescale_beOf
-- name    : GlobalTheory.BiextInhab.rescale_beOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:30:11.92226+00:00
-- url     : https://prove2.me/theorems/4c8d5325-caec-4bf3-872d-6831bf50efa5
-- title:
--   Biext Inhab: rescale be Of
-- statement:
--   The Biext Inhab construction uses the rescale be Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L490-L493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L490-L493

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

theorem GlobalTheory.BiextInhab.rescale_beOf {h : ZMod d → MvPowerSeries (ZMod d) ℂ_[l]} (hh : IsInv l h) (M : ℕ) (w : ZMod d → ℂ_[l])
    (hw : ∀ s, w (s - 2) ^ (l ^ 2) = w s) : rescale w (beOf M h) = (w 0 ^ M * w 1 ^ M) • beOf M h := by sorry
