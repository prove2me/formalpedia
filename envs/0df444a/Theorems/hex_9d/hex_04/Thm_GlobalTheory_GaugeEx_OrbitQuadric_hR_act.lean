-- Prove2me | Theorems.hex_9d.hex_04.Thm_GlobalTheory_GaugeEx_OrbitQuadric_hR_act
-- name    : GlobalTheory.GaugeEx.OrbitQuadric.hR_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:41:32.52992+00:00
-- url     : https://prove2.me/theorems/9d04a673-0ed9-54f5-b4b7-9221799b9a8f
-- title:
--   Orbit Quadric: h R act
-- statement:
--   The Orbit Quadric construction uses the h R act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianQuadraticFormOrbitRationalVectorEq.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianQuadraticFormOrbitRationalVectorEq.lean#L38-L44

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_9d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticFormOrbitRationalVectorEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.OrbitQuadric
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem GlobalTheory.GaugeEx.OrbitQuadric.hR_act (k : HA R σ J) (x y : Fin M → R ⊗[F] E) :
    hR R σ J ((HA.mat R σ J k).1 *ᵥ x) ((HA.mat R σ J k).1 *ᵥ y) = hR R σ J x y := by sorry
