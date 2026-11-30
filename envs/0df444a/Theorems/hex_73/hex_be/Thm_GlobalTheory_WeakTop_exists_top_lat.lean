-- Prove2me | Theorems.hex_73.hex_be.Thm_GlobalTheory_WeakTop_exists_top_lat
-- name    : GlobalTheory.WeakTop.exists_top_lat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:24:44.402193+00:00
-- url     : https://prove2.me/theorems/73be05a2-ba35-4396-96d6-ecf8b5612320
-- title:
--   Weak Top: exists top lat
-- statement:
--   The Weak Top construction uses the exists top lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L339-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L339-L381

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}

theorem GlobalTheory.WeakTop.exists_top_lat {G L O W : Type} [Group G] [TopologicalSpace G] [Field L] [Algebra ℚ_[l] L]
    [CommRing O] [Algebra O L] [TopologicalSpace L] [Algebra ℤ_[l] O] [FiniteDimensional ℚ_[l] L]
    [IsTopologicalRing L] [T2Space L] [ContinuousSMul ℚ_[l] L] [Module.Free ℤ_[l] O]
    [Module.Finite ℤ_[l] O]
    (hc : ∀ c : ℤ_[l], algebraMap O L (algebraMap ℤ_[l] O c) =
      algebraMap ℚ_[l] L (algebraMap ℤ_[l] ℚ_[l] c))
    [CommRing W] [Algebra ℤ_[l] W] [TopologicalSpace W] [IsTopologicalRing W] [T2Space W]
    (hW : Continuous (algebraMap ℤ_[l] W)) (hi : Function.Injective (algebraMap ℤ_[l] W))
    (σ : G → (W →ₐ[ℤ_[l]] W)) (hσ : Continuous fun q : G × W => σ q.1 q.2)
    (T : LocLat G ℚ_[l] L O) :
    ∃ τ : TopologicalSpace (TW (O ⊗[ℤ_[l]] W) T), letI := τ
      T2Space (TW (O ⊗[ℤ_[l]] W) T) ∧ IsTopologicalAddGroup (TW (O ⊗[ℤ_[l]] W) T) ∧
      Continuous (fun q : G × TW (O ⊗[ℤ_[l]] W) T =>
        TWact (Algebra.TensorProduct.map (AlgHom.id O O) (σ q.1)) T q.1 q.2) ∧
      Topology.IsEmbedding (fun t : ↥T.L.T => (1 : O ⊗[ℤ_[l]] W) ⊗ₜ[O] t) ∧
      CompactSpace ↥T.L.T ∧ ∀ U ∈ nhds (0 : ↥T.L.T), ∃ k : ℕ, ∀ t : ↥T.L.T, l ^ k • t ∈ U := by sorry
