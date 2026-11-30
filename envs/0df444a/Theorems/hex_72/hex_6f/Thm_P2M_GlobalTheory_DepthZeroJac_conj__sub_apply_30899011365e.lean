-- Prove2me | Theorems.hex_72.hex_6f.Thm_P2M_GlobalTheory_DepthZeroJac_conj__sub_apply_30899011365e
-- name    : P2M_GlobalTheory_DepthZeroJac_conj__sub_apply_30899011365e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:11.569979+00:00
-- url     : https://prove2.me/theorems/726f7eb6-e0dd-5a01-b991-f65746837e75
-- title:
--   P2 M Global Theory Depth Zero Jac conj  sub apply 30899011365e: P2 M Global Theory Depth Zero Jac conj  sub apply 30899011365e
-- statement:
--   The P2 M Global Theory Depth Zero Jac conj  sub apply 30899011365e construction uses the P2 M Global Theory Depth Zero Jac conj  sub apply 30899011365e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L257-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L257-L263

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
variable {n s : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin n) {c : k} (hc : c ≠ 0)

theorem P2M_GlobalTheory_DepthZeroJac_conj__sub_apply_30899011365e (C : Fin s → ℕ) (g : GL (Fin n) k) (i j : Fin n) :
    (((dia e hc C)⁻¹ * g * dia e hc C).val - 1) i j =
      (c ^ C (blk e i))⁻¹ * (g.val - 1) i j * c ^ C (blk e j) := by sorry

alias «GlobalTheory».«DepthZeroJac».«conj'_sub_apply» := P2M_GlobalTheory_DepthZeroJac_conj__sub_apply_30899011365e
