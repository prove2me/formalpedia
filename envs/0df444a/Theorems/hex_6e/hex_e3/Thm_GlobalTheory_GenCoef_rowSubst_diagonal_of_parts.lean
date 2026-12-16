-- Prove2me | Theorems.hex_6e.hex_e3.Thm_GlobalTheory_GenCoef_rowSubst_diagonal_of_parts
-- name    : GlobalTheory.GenCoef.rowSubst_diagonal_of_parts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T17:06:17.344468+00:00
-- url     : https://prove2.me/theorems/6ee374db-4038-5e98-a665-a79c11bed912
-- title:
--   Gen Coef: row Subst diagonal of parts
-- statement:
--   The Gen Coef construction uses the row Subst diagonal of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericRowCoefMemCoefAlgebraOfDomain.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericRowCoefMemCoefAlgebraOfDomain.lean#L27-L30

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_76.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChange
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_f0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubstDualWeylExpressibleMatrixMulClosedStatement
import Definitions.hex_bb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyDiagonalEqSumComponentsStatement
import Definitions.hex_82.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerRowOperatorMemDualWeylEndSubalgebraStatement
import Definitions.hex_57.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyTransvectionEqSumStatement
import Definitions.hex_10.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfMemDualWeylLatticeStatement
import Definitions.hex_3a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddStrictLowerMemClosureTransvectionStatement
import Definitions.hex_d3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddStrictUpperMemClosureTransvectionStatement
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGaussFactorisationCoeffSmulInjectiveStatement
import Definitions.hex_93.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyEqEvalGenericRowSubstitStatement
import Definitions.hex_50.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRowSubstitutionCoeffExponentLeDegreeStatement
import Definitions.hex_8f.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRowCoefMemCoefAlgebraOfDomain
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_IsLogBounded_diagonal
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility
open GlobalTheory GlobalTheory.GenCoef

theorem GlobalTheory.GenCoef.rowSubst_diagonal_of_parts : ∀ (O : Type) [CommRing O] (N : ℕ) (R : Type) [CommRing R] [Algebra O R] (d : Fin N → R) (D : ℕ)
    (f : MvPolynomial (Fin N × Fin N) O), f.totalDegree ≤ D →
    rowSubst O N R (Matrix.diagonal d) f = ∑ w ∈ Fintype.piFinset (fun _ : Fin N => Finset.range (D + 1)),
      (∏ a, d a ^ w a) • MvPolynomial.map (algebraMap O R) (weightedHomogeneousComponent (rowW N N) w f) := by sorry
