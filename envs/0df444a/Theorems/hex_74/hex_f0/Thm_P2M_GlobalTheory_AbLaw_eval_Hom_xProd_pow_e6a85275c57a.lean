-- Prove2me | Theorems.hex_74.hex_f0.Thm_P2M_GlobalTheory_AbLaw_eval_Hom_xProd_pow_e6a85275c57a
-- name    : P2M_GlobalTheory_AbLaw_eval_Hom_xProd_pow_e6a85275c57a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:36:32.663837+00:00
-- url     : https://prove2.me/theorems/74f0d883-56c8-4d6b-b6fe-b41187db734b
-- title:
--   P2 M Global Theory Ab Law eval Hom x Prod pow e6a85275c57a: P2 M Global Theory Ab Law eval Hom x Prod pow e6a85275c57a
-- statement:
--   The P2 M Global Theory Ab Law eval Hom x Prod pow e6a85275c57a construction uses the P2 M Global Theory Ab Law eval Hom x Prod pow e6a85275c57a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/TwistedSectionsLocaliseToCharts.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/TwistedSectionsLocaliseToCharts.lean#L18-L22

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_d8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemNonzeroLocusIffMemBasicOpenChart
import Definitions.hex_40.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsNhdsPowMulTwCoordEqZero
import Definitions.hex_9e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsTwExtendPowMul
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulOfTwCoord
import Definitions.hex_83.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TwistedSectionsLocaliseToCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.AbLaw

theorem P2M_GlobalTheory_AbLaw_eval_Hom_xProd_pow_e6a85275c57a {ι : Type} {R B : Type*} [CommRing R] [CommRing B] (c : R →+* B)
    (b : ι → B) (I : Finset ι) (k : ℕ) :
    MvPolynomial.eval₂Hom c b (xProd R I ^ k) = (∏ i ∈ I, b i) ^ k := by sorry

alias «GlobalTheory».«AbLaw».«eval₂Hom_xProd_pow» := P2M_GlobalTheory_AbLaw_eval_Hom_xProd_pow_e6a85275c57a
