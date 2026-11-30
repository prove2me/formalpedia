-- Prove2me | Theorems.hex_7e.hex_14.Thm_GlobalTheory_BiextInhab_pow_pow_congr
-- name    : GlobalTheory.BiextInhab.pow_pow_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:46.492765+00:00
-- url     : https://prove2.me/theorems/7e1406b2-ad1b-5cf3-b84b-baa7e81b2963
-- title:
--   Biext Inhab: pow pow congr
-- statement:
--   The Biext Inhab construction uses the pow pow congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L461-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L461-L472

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

theorem GlobalTheory.BiextInhab.pow_pow_congr {u : ℂ_[l]} (hu : u ^ (l ^ d - 1) = 1) {a b : ℕ} (h : a ≡ b [MOD d]) :
    u ^ (l ^ a) = u ^ (l ^ b) := by sorry
