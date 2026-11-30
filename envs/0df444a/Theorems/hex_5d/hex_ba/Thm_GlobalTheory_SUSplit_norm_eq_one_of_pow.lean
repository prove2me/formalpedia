-- Prove2me | Theorems.hex_5d.hex_ba.Thm_GlobalTheory_SUSplit_norm_eq_one_of_pow
-- name    : GlobalTheory.SUSplit.norm_eq_one_of_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:43:10.843148+00:00
-- url     : https://prove2.me/theorems/5dba787b-2e5f-54b4-b86e-b6d3b9314228
-- title:
--   SUSplit: norm eq one of pow
-- statement:
--   The SUSplit construction uses the norm eq one of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryToSpecialUnitaryLocal.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryToSpecialUnitaryLocal.lean#L18-L20

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUSplit
variable {n : ℕ}

theorem GlobalTheory.SUSplit.norm_eq_one_of_pow {c : ℂ} (hn : n ≠ 0) (h : ‖c ^ n‖ = 1) : ‖c‖ = 1 := by sorry
