-- Prove2me | Theorems.hex_d7.hex_cf.Thm_GlobalTheory_WeakTop_coords_map
-- name    : GlobalTheory.WeakTop.coords_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:53:25.12382+00:00
-- url     : https://prove2.me/theorems/d7cf6d6d-9164-4430-af7b-2b0709943b39
-- title:
--   Weak Top: coords map
-- statement:
--   The Weak Top construction uses the coords map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L212-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L212-L234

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
variable {R O W T ι : Type} [CommRing R] [CommRing O] [Algebra R O] [CommRing W] [Algebra R W]
  [AddCommGroup T] [Module O T] [Module R T] [IsScalarTower R O T] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.WeakTop.coords_map (b : Module.Basis ι R T) (σ : W →ₐ[R] W) (ρ : T →ₗ[O] T)
    (x : (O ⊗[R] W) ⊗[O] T) (i : ι) :
    coords W O b (TensorProduct.map
      (Algebra.TensorProduct.map (AlgHom.id O O) σ).toLinearMap ρ x) i =
      ∑ j, algebraMap R W (b.repr (ρ (b j)) i) * σ (coords W O b x j) := by sorry
