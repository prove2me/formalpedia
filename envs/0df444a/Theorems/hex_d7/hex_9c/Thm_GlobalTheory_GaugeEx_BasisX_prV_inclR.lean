-- Prove2me | Theorems.hex_d7.hex_9c.Thm_GlobalTheory_GaugeEx_BasisX_prV_inclR
-- name    : GlobalTheory.GaugeEx.BasisX.prV_inclR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:24.583329+00:00
-- url     : https://prove2.me/theorems/d79cca63-3005-5786-ab6b-109662d54be2
-- title:
--   Basis X: pr V incl R
-- statement:
--   The Basis X construction uses the pr V incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StdHermitianFibreProductChangeOfBasis.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StdHermitianFibreProductChangeOfBasis.lean#L61-L63

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_de.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasuresTransportUnitarySimilitudeStatement
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaHaarModulusCmFieldElementStatement
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureSmulFactorsEqSmulStatement
import Definitions.hex_30.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActioStatement
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasis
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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.BasisX
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.GaugeEx.BasisX.prV_inclR (v : HeightOneSpectrum (𝓞 F)) (e : E) :
    prV v (inclR (AF F) e) = inclR (Fv F v) e := by sorry
