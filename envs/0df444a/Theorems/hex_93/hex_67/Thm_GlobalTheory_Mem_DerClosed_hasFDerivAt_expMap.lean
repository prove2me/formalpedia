-- Prove2me | Theorems.hex_93.hex_67.Thm_GlobalTheory_Mem_DerClosed_hasFDerivAt_expMap
-- name    : GlobalTheory.Mem.DerClosed.hasFDerivAt_expMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:05:36.070851+00:00
-- url     : https://prove2.me/theorems/936712a9-38fa-57ab-95fe-f2a17a30f8ed
-- title:
--   Der Closed: has FDeriv At exp Map
-- statement:
--   The Der Closed construction uses the has FDeriv At exp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSmoothFunctionsOfClosedRightDerivatives.lean#L105-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSmoothFunctionsOfClosedRightDerivatives.lean#L105-L144

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DerClosed
open GlobalTheory.SmoothForms GlobalTheory.SmoothForms.SecondKind NormedSpace Filter Asymptotics
open scoped ContDiff Topology
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {𝔸 L G : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Group G] {σ : 𝔸 →ₗ[ℝ] 𝔸} {j : L →ₗ[ℝ] 𝔸} {s : 𝔸 → G}

theorem GlobalTheory.Mem.DerClosed.hasFDerivAt_expMap (H : IsLieData σ j s) (hl : HasLog σ j) {ι : Type} [Fintype ι] (l : ι → L →L[ℝ] ℝ)
    (b : ι → L) (hb : ∑ i, (l i).smulRight (b i) = ContinuousLinearMap.id ℝ L) {φ : G → ℂ} {φ' : ι → G → ℂ}
    (hd : ∀ i g, HasDerivAt (fun t : ℝ => φ (g * expMap j s (t • b i))) (φ' i g) 0) (g : G)
    (hc : ∀ i, ContinuousOn (fun u => φ' i (g * s u)) {u | σ u * u = 1}) :
    HasFDerivAt (fun X => φ (g * expMap j s X)) (∑ i, (l i).smulRight (φ' i g)) 0 := by sorry
