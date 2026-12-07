-- Prove2me | Theorems.hex_9c.hex_e0.Thm_GlobalTheory_HSShort_SlopeTop_mh_mul
-- name    : GlobalTheory.HSShort.SlopeTop.mh_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:10:26.385949+00:00
-- url     : https://prove2.me/theorems/9ce0b519-f9d7-5662-b651-7bdfee4d2d1e
-- title:
--   Slope Top: mh mul
-- statement:
--   The Slope Top construction uses the mh mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeLowerBoundTopLatticeOffHypersurface.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeLowerBoundTopLatticeOffHypersurface.lean#L27-L33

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
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_HSShort_DetHom_mh_mul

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

theorem GlobalTheory.HSShort.SlopeTop.mh_mul {R : Type*} [CommSemiring R] {B n : ℕ} {a a' c : Fin B → ℕ} {p q : MvPolynomial (Fin B × Fin n) R}
    (hp : IsMultiHomogeneous a p) (hq : IsMultiHomogeneous a' q) (hc : ∀ b, c b = a b + a' b) :
    IsMultiHomogeneous c (p * q) := by sorry
