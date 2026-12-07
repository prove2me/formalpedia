-- Prove2me | Theorems.hex_6c.hex_51.Thm_GlobalTheory_HSShort_SlopeTop_sum_three
-- name    : GlobalTheory.HSShort.SlopeTop.sum_three
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:10:13.638016+00:00
-- url     : https://prove2.me/theorems/6c5147a8-52c0-541d-bb39-21b6e7ff5327
-- title:
--   Slope Top: sum three
-- statement:
--   The Slope Top construction uses the sum three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeLowerBoundTopLatticeOffHypersurface.lean#L87-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeLowerBoundTopLatticeOffHypersurface.lean#L87-L100

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRightInvOfSpan
import Definitions.hex_f9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDegreeGeHeightPolynomialVectorsDetStatement
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiformHeightLowerBoundStatement
import Definitions.hex_22.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamComplexTensorNormColumnUnitSpheresLeStatement
import Definitions.hex_a7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShortColumnsDetNeZeroHilbertSamuelStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDeepestFiltrationStepEqRationalStatement
import Definitions.hex_19.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdOfSpecialisations
import Definitions.hex_6a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClaimSOfNumbers
import Definitions.hex_51.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetRationalSectionsEqPowProductLinearFormsStatement
import Definitions.hex_7e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousCofactor
import Definitions.hex_5a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetIsMultiHomogeneous
import Definitions.hex_1e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffLinearSubstColumnMemIntegralLatticeStatement
import Definitions.hex_25.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialCountsDegreeAndWeightedSum
import Definitions.hex_cd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeLowerBoundTopLatticeOffHypersurface
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.SlopeTop

theorem GlobalTheory.HSShort.SlopeTop.sum_three {d : ℕ} (P Q : Fin d → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ k, P k → ¬ Q k)
    {M : Type*} [AddCommMonoid M] (g : Fin d → M) (x y z : M)
    (hx : ∀ k, P k → g k = x) (hy : ∀ k, Q k → g k = y) (hz : ∀ k, ¬ P k → ¬ Q k → g k = z) :
    ∑ k, g k = (Finset.univ.filter P).card • x + (Finset.univ.filter Q).card • y +
      (Finset.univ.filter fun k => ¬ P k ∧ ¬ Q k).card • z := by sorry
