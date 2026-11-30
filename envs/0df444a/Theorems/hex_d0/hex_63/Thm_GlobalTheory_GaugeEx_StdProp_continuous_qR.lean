-- Prove2me | Theorems.hex_d0.hex_63.Thm_GlobalTheory_GaugeEx_StdProp_continuous_qR
-- name    : GlobalTheory.GaugeEx.StdProp.continuous_qR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:54:30.661576+00:00
-- url     : https://prove2.me/theorems/d0638ac9-3ff4-5f45-90e1-02987383672f
-- title:
--   Std Prop: continuous q R
-- statement:
--   The Std Prop construction uses the continuous q R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StdHermitianFibreMeasureInvariantOrbitFiniteNonz.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StdHermitianFibreMeasureInvariantOrbitFiniteNonz.lean#L26-L32

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_a1.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitPropsStatement
import Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_a3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureBasicPropertiesStatement
import Definitions.hex_30.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActioStatement
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticUnitaryLocalComponents
import Definitions.hex_2e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVectorStatement
import Definitions.hex_9f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonz
import Theorems.hex_05.hex_72.Thm_GlobalTheory_GaugeEx_FibBasic_continuous_qR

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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.StdProp
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem GlobalTheory.GaugeEx.StdProp.continuous_qR [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous fun X : Fin 1 → Fin M → R ⊗[F] E => qR R σ J (X 0) := by sorry
