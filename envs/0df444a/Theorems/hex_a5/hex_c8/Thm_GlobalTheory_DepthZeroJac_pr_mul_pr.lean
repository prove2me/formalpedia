-- Prove2me | Theorems.hex_a5.hex_c8.Thm_GlobalTheory_DepthZeroJac_pr_mul_pr
-- name    : GlobalTheory.DepthZeroJac.pr_mul_pr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:09:20.934576+00:00
-- url     : https://prove2.me/theorems/a5c820ab-257f-54e3-b022-21111f7fc8c6
-- title:
--   Depth Zero Jac: pr mul pr
-- statement:
--   The Depth Zero Jac construction uses the pr mul pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L158-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L158-L159

import Mathlib
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthZeroJac
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.StepData GlobalTheory.IwahoriInj ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n s : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin n) (T : Finset (Fin s))
variable {A : Type} [Ring A]

theorem GlobalTheory.DepthZeroJac.pr_mul_pr : pr e T A * pr e T A = pr e T A := by sorry
