-- Prove2me | Theorems.hex_cc.hex_fb.Thm_GlobalTheory_GraphLocal_height_ge_of_X_sub_C_mem
-- name    : GlobalTheory.GraphLocal.height_ge_of_X_sub_C_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:52:53.446893+00:00
-- url     : https://prove2.me/theorems/ccfbb1ff-6a25-577d-ad93-d262b5e01517
-- title:
--   Graph Local: height ge of X sub C mem
-- statement:
--   The Graph Local construction uses the height ge of X sub C mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingKrullDimLocalizationGraphIdealMinimalPrime.lean#L22-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingKrullDimLocalizationGraphIdealMinimalPrime.lean#L22-L47

import Mathlib
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_a9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoePolyMapX
import Definitions.hex_32.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphIdealLocalizationMaximalIdealEqSpanStatement
import Definitions.hex_45.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingOfVarietyPointLocalizationPlaceTensorStatement
import Definitions.hex_fb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTrBasisInImageOfFractionFieldStatement
import Definitions.hex_8f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAevalDvrPlaceRingUniformiserResidueLiftsStatement
import Definitions.hex_8d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorSubalgebraMvPolynomialEvalOfFlatAevalStatement
import Definitions.hex_9a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimLocalizationGraphIdealMinimalPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair GlobalTheory.GraphLocal
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GraphLocal

theorem GlobalTheory.GraphLocal.height_ge_of_X_sub_C_mem : ∀ {F : Type} [Field F] (m : ℕ) (c : Fin m → F) (P : Ideal (MvPolynomial (Fin m) F))
    [P.IsPrime], (∀ i, MvPolynomial.X i - MvPolynomial.C (c i) ∈ P) → (m : ℕ∞) ≤ P.height := by sorry
