-- Prove2me | Theorems.hex_b7.hex_04.Thm_GlobalTheory_BiextInhab_exists_isBe_and_bridge
-- name    : GlobalTheory.BiextInhab.exists_isBe_and_bridge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:16:42.22712+00:00
-- url     : https://prove2.me/theorems/b7040055-6e53-5069-884d-8c3ddf77574d
-- title:
--   Biext Inhab: exists is Be and bridge
-- statement:
--   The Biext Inhab construction uses the exists is Be and bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L644-L649
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L644-L649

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

theorem GlobalTheory.BiextInhab.exists_isBe_and_bridge :
    (∀ (l : ℕ) [Fact l.Prime] (d : ℕ) [NeZero d], 5 ≤ l → Even d →
      ∃ be : MvPowerSeries (ZMod d) ℂ_[l], be ≠ 0 ∧ IsBe d be) ∧
    ∀ (l : ℕ) [Fact l.Prime] (d : ℕ) [NeZero d] {β : Type} (b : β) (s : ZMod d),
      laAt (l := l) (fun r : ZMod d => (r, b)) s = jetLogG l d (s, b) := by sorry
