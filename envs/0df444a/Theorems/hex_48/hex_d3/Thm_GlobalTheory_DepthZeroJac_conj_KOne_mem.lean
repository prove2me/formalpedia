-- Prove2me | Theorems.hex_48.hex_d3.Thm_GlobalTheory_DepthZeroJac_conj_KOne_mem
-- name    : GlobalTheory.DepthZeroJac.conj_KOne_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:52:51.783711+00:00
-- url     : https://prove2.me/theorems/48d3e30b-1c28-5b69-bc0d-df6abf6c23a7
-- title:
--   Depth Zero Jac: conj KOne mem
-- statement:
--   The Depth Zero Jac construction uses the conj KOne mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L386-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L386-L432

import Mathlib
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind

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
variable {n s : ℕ} {d : Fin s → ℕ}
variable {e : (Σ a, Fin (d a)) ≃ Fin n} {T : Finset (Fin s)} {c : k} {hc : c ≠ 0}
variable (hc1 : Deep 1 c) (hc2 : Deep (-1) c⁻¹)
include hc1 hc2

theorem GlobalTheory.DepthZeroJac.conj_KOne_mem (hT : ∀ a b : Fin s, a ≤ b → b ∈ T → a ∈ T) {g : GL (Fin n) k} (hg : g ∈ KOne k (Fin n)) :
    (dia e hc (ind T))⁻¹ * g * dia e hc (ind T) ∈ Gp e := by sorry
