-- Prove2me | Theorems.hex_83.hex_13.Thm_GlobalTheory_GLm_SubfieldCount_num_bound
-- name    : GlobalTheory.GLm.SubfieldCount.num_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:13:02.377416+00:00
-- url     : https://prove2.me/theorems/8313b30b-c3d8-5d04-b24d-5394f9b038ba
-- title:
--   Subfield Count: num bound
-- statement:
--   The Subfield Count construction uses the num bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardProperSubfieldElementsLt.lean#L27-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardProperSubfieldElementsLt.lean#L27-L53

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_f0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardProperSubfieldElementsLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.SubfieldCount

theorem GlobalTheory.GLm.SubfieldCount.num_bound {g : ℕ} (hg : 5 ≤ g) {d : ℕ} (hd : 0 < d) :
    2 * d * (∑ e ∈ Finset.range (d / 2), (g ^ (e + 1) - 1)) < g ^ d - 1 := by sorry
