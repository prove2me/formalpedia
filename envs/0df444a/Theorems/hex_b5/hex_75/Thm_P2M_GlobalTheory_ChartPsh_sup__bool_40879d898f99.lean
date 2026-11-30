-- Prove2me | Theorems.hex_b5.hex_75.Thm_P2M_GlobalTheory_ChartPsh_sup__bool_40879d898f99
-- name    : P2M_GlobalTheory_ChartPsh_sup__bool_40879d898f99
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:26:12.883855+00:00
-- url     : https://prove2.me/theorems/b5752c3c-f1bd-441a-9970-8678797f2d09
-- title:
--   P2 M Global Theory Chart Psh sup  bool 40879d898f99: P2 M Global Theory Chart Psh sup  bool 40879d898f99
-- statement:
--   The P2 M Global Theory Chart Psh sup  bool 40879d898f99 construction uses the P2 M Global Theory Chart Psh sup  bool 40879d898f99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartPotentialContinuousOn.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartPotentialContinuousOn.lean#L17-L22

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_76.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPotentialContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChartPsh
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]

theorem P2M_GlobalTheory_ChartPsh_sup__bool_40879d898f99 (a c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun b : Bool => if b then a else c) = max a c := by sorry

alias «GlobalTheory».«ChartPsh».«sup'_bool» := P2M_GlobalTheory_ChartPsh_sup__bool_40879d898f99
