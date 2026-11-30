-- Prove2me | Theorems.hex_8b.hex_fe.Thm_GlobalTheory_DepthZeroJac_apply_conj
-- name    : GlobalTheory.DepthZeroJac.apply_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:52:44.003594+00:00
-- url     : https://prove2.me/theorems/8bfe45fa-55cb-5bfc-b251-8a9821129735
-- title:
--   Depth Zero Jac: apply conj
-- statement:
--   The Depth Zero Jac construction uses the apply conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L597-L598
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L597-L598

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
variable {n s : ℕ} {d : Fin s → ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {e : (Σ a, Fin (d a)) ≃ Fin n} {π : Representation ℂ (GL (Fin n) k) V} {c : k} {hc : c ≠ 0}
  (hc1 : Deep 1 c) (hc2 : Deep (-1) c⁻¹)
include hc1 hc2

theorem GlobalTheory.DepthZeroJac.apply_conj (g h : GL (Fin n) k) (w : V) : π g (π h w) = π h (π (h⁻¹ * g * h) w) := by sorry
