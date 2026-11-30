-- Prove2me | Theorems.hex_d2.hex_8e.Thm_GlobalTheory_LeastVar_least_variation_continuity
-- name    : GlobalTheory.LeastVar.least_variation_continuity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:50:37.949054+00:00
-- url     : https://prove2.me/theorems/d28e4ad9-f2ec-5ac0-aeeb-a1f276debc30
-- title:
--   Least Var: least variation continuity
-- statement:
--   The Least Var construction uses the least variation continuity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TruncatedLeastLatticeSizeRightTranslateLowerBoun.lean#L310-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TruncatedLeastLatticeSizeRightTranslateLowerBoun.lean#L310-L314

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorantsStatement
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeRightTranslateLowerBoun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.LeastVar

theorem GlobalTheory.LeastVar.least_variation_continuity : ∀ I : AutInst, 1 ≤ I.n → (∀ x k : I.GA, k.2 ∈ I.Kset → least I x * Real.exp (-((∑ v, dOp (uMat (k.1 v))) / I.f)) ≤ least I (x * k) ∧ tau1 I x * Real.exp (-((∑ v, dOp (uMat (k.1 v))) / I.f)) ≤ tau1 I (x * k)) ∧ Continuous (least I) ∧ Continuous (tau1 I) := by sorry
