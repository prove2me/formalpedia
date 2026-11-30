-- Prove2me | Theorems.hex_9e.hex_09.Thm_GlobalTheory_ChartPsh_local_form
-- name    : GlobalTheory.ChartPsh.local_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:03:35.101772+00:00
-- url     : https://prove2.me/theorems/9e0901cf-ccae-4012-95a5-a8a2b5697d50
-- title:
--   Chart Psh: local form
-- statement:
--   The Chart Psh construction uses the local form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartPotentialContinuousOn.lean#L24-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartPotentialContinuousOn.lean#L24-L58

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

theorem GlobalTheory.ChartPsh.local_form (A : FinHolAtlas D Y) (Θ : LocPot Y) (u : Y → ℝ) (S : Set Y) (x : Y)
    (Φ : OpenPartialHomeomorph Y (Fin D → ℂ)) (hS : IsOpen S) (hΘ : IsPotential A Θ)
    (hu : A.SmoothOn S u) (hN : SumNonnegOn A Θ u S) (hΦ : IsCompatChart A Φ)
    {w₀ : Fin D → ℂ} (hw : w₀ ∈ Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) :
    ContDiffAt ℝ 2 (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) w₀ ∧
      ∀ v, 0 ≤ levi (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) w₀ v := by sorry
