-- Prove2me | Theorems.hex_7a.hex_01.Thm_GlobalTheory_GaugeEx_FibProp_q_scale
-- name    : GlobalTheory.GaugeEx.FibProp.q_scale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:17.008118+00:00
-- url     : https://prove2.me/theorems/7a0116d7-3445-5cec-9570-8a1241cf5bf3
-- title:
--   Fib Prop: q scale
-- statement:
--   The Fib Prop construction uses the q scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FibreMeasureInvariantSupportedOrbitNeZero.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FibreMeasureInvariantSupportedOrbitNeZero.lean#L61-L65

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_a1.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitPropsStatement
import Definitions.hex_de.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasuresTransportUnitarySimilitudeStatement
import Definitions.hex_59.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusTensorEqModulusNormStatement
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_1c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmExtensionLocalFieldProductRingExistsSmulEqStatement
import Definitions.hex_0e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.FibProp
variable {F E : Type} [Field F] [Field E] [Algebra F E]
  (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem GlobalTheory.GaugeEx.FibProp.q_scale (r : R) (z : Fin M → R ⊗[F] E) :
    qR R σ J (algebraMap R (R ⊗[F] E) r • z) = r * r * qR R σ J z := by sorry
