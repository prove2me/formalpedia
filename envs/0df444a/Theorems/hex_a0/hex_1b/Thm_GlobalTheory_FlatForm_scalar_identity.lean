-- Prove2me | Theorems.hex_a0.hex_1b.Thm_GlobalTheory_FlatForm_scalar_identity
-- name    : GlobalTheory.FlatForm.scalar_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:47:27.655925+00:00
-- url     : https://prove2.me/theorems/a01baf75-fa71-5193-a593-137c317d7484
-- title:
--   Flat Form: scalar identity
-- statement:
--   The Flat Form construction uses the scalar identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatVectorEqGaussSumSmulCentralTranslate.lean#L221-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatVectorEqGaussSumSmulCentralTranslate.lean#L221-L249

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_cf.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OmegaQEqGaussMulFlatTransform
import Definitions.hex_e2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftVectorEqUnitMulDilatedFlatDatum
import Definitions.hex_73.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVectorEqUnitMulCentralTranslateLiftVector
import Definitions.hex_ce.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjFourierCoefficientsConjugateTuples
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusActionIntegrality
import Definitions.hex_c1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddSumEqProd
import Definitions.hex_f9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilOperatorIdempotentSumVacuumNormalisedSum
import Definitions.hex_2a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarDilationElementSupportDetPullback
import Definitions.hex_63.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepApplyEqSmulOfHalfIndicatorBaseStatement
import Definitions.hex_00.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKernelTypePlaceThetaVectorLatticeFixedStatement
import Definitions.hex_6b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumHeisenbergTranslatesBaseVectorEqCardSmulStatement
import Definitions.hex_a8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVectorEqGaussSumSmulCentralTranslate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.FlatForm

theorem GlobalTheory.FlatForm.scalar_identity {ι : Type} (Q : Finset ι) (q : ι → ℕ) (g : ι → ℂ) (b ξ : ℂ) (n a : ℕ) (hq : ∀ P ∈ Q, q P ≠ 0) :
    ((b * ξ⁻¹ * ((Real.sqrt ((((∏ P ∈ Q, q P) ^ (n * (2 * a + 1)) : ℕ) : ℝ)) : ℝ) : ℂ)) *
      (∏ P ∈ Q, ((q P : ℂ) ^ (n * (2 * a + 1)) * (g P)⁻¹))⁻¹)⁻¹ =
    (b * ∏ P ∈ Q, (((Real.sqrt (q P : ℝ) : ℝ) : ℂ)⁻¹) ^ n)⁻¹ * (((∏ P ∈ Q, q P) ^ (n * a) : ℕ) : ℂ) *
      (∏ P ∈ Q, g P) ^ (-1 : ℤ) * ξ := by sorry
