-- Prove2me | Theorems.hex_61.hex_76.Thm_GlobalTheory_GaugeEx_SwapLoc_ratTup_lrAct
-- name    : GlobalTheory.GaugeEx.SwapLoc.ratTup_lrAct
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:32:58.943821+00:00
-- url     : https://prove2.me/theorems/61768aca-a4ce-5c02-91aa-75bd74157a49
-- title:
--   Swap Loc: rat Tup lr Act
-- statement:
--   The Swap Loc construction uses the rat Tup lr Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoStepMeasureOrthogonalBasisSwapLocal.lean#L162-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoStepMeasureOrthogonalBasisSwapLocal.lean#L162-L165

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_c6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonalStatement
import Definitions.hex_a1.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitPropsStatement
import Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_e0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarMeasureGramGL2ActionTensorStatement
import Definitions.hex_49.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VectorTupleProductMeasureTwoSidedActionStatement
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_f2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompactsStatement
import Definitions.hex_c5.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepMeasureOrthogonalBasisSwapLocal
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
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.SwapLoc
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E)

theorem GlobalTheory.GaugeEx.SwapLoc.ratTup_lrAct {n M : ℕ} (γ : Matrix (Fin n) (Fin n) E) (X : Fin n → Fin M → E) :
    ratTup (F := F) R (lrAct 1 γ X) = lrAct 1 (γ.map (inclR R)) (ratTup (F := F) R X) := by sorry
