-- Prove2me | Theorems.hex_57.hex_79.Thm_P2M_GlobalTheory_DepthZeroJac_mem_U_iff__04717dcd877f
-- name    : P2M_GlobalTheory_DepthZeroJac_mem_U_iff__04717dcd877f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:16.264308+00:00
-- url     : https://prove2.me/theorems/57798511-22b9-5875-84f1-53201c140097
-- title:
--   P2 M Global Theory Depth Zero Jac mem U iff  04717dcd877f: P2 M Global Theory Depth Zero Jac mem U iff  04717dcd877f
-- statement:
--   The P2 M Global Theory Depth Zero Jac mem U iff  04717dcd877f construction uses the P2 M Global Theory Depth Zero Jac mem U iff  04717dcd877f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L195-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L195-L212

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

theorem P2M_GlobalTheory_DepthZeroJac_mem_U_iff__04717dcd877f (u : (Matrix (Fin n) (Fin n) A)ˣ) :
    u ∈ GlobalTheory.OppRad.U (qr e T A) (pr e T A) ↔ ∀ i j, ¬ (blk e i ∉ T ∧ blk e j ∈ T) → (u.val - 1) i j = 0 := by sorry

alias «GlobalTheory».«DepthZeroJac».«mem_U_iff'» := P2M_GlobalTheory_DepthZeroJac_mem_U_iff__04717dcd877f
