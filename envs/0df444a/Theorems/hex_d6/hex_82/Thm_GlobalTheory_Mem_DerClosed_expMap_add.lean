-- Prove2me | Theorems.hex_d6.hex_82.Thm_GlobalTheory_Mem_DerClosed_expMap_add
-- name    : GlobalTheory.Mem.DerClosed.expMap_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:05:14.951501+00:00
-- url     : https://prove2.me/theorems/d682189e-e652-591f-8609-a3e238cbfdc9
-- title:
--   Der Closed: exp Map add
-- statement:
--   The Der Closed construction uses the exp Map add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSmoothFunctionsOfClosedRightDerivatives.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSmoothFunctionsOfClosedRightDerivatives.lean#L53-L60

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

theorem GlobalTheory.Mem.DerClosed.expMap_add (H : IsLieData σ j s) (X : L) (t u : ℝ) :
    expMap j s ((t + u) • X) = expMap j s (t • X) * expMap j s (u • X) := by sorry
