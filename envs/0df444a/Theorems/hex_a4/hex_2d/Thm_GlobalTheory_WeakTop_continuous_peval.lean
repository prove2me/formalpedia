-- Prove2me | Theorems.hex_a4.hex_2d.Thm_GlobalTheory_WeakTop_continuous_peval
-- name    : GlobalTheory.WeakTop.continuous_peval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:19:34.342171+00:00
-- url     : https://prove2.me/theorems/a42dd2f6-514b-5994-abca-5cd6b80de698
-- title:
--   Weak Top: continuous peval
-- statement:
--   The Weak Top construction uses the continuous peval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L118-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L118-L129

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology TensorProduct
open GlobalTheory GlobalTheory.WeakTop
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [TopologicalSpace R]

theorem GlobalTheory.WeakTop.continuous_peval [IsTopologicalRing R] {k : ℕ} (φ : MvPolynomial (Fin k × ℕ) ℤ)
    {X : Type} [TopologicalSpace X] (f : X → Fin k → ℕ → R) (hf : Continuous f) :
    Continuous fun x => WittVector.peval φ (f x) := by sorry
