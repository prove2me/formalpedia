-- Prove2me | Theorems.hex_4c.hex_6c.Thm_Formalism_L2_DIV_Inst_height_three
-- name    : Formalism.L2.DIV.Inst.height_three
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:59:09.44644+00:00
-- url     : https://prove2.me/theorems/4c6c1783-447e-5f13-9d7c-ef480ee0177a
-- title:
--   Inst: height three
-- statement:
--   The Inst construction uses the height three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean#L1647-L1679
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean#L1647-L1679

import Mathlib
import Definitions.hex_bc.hex_82.Def_Formalism_LocalToGlobal_Divisibility_Inputs
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_b3.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteForms_QuadraticExampleRankThreePackage
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_72.hex_d7.Def_Formalism_DivisorInequality_BaseLevelBoundsWithCovolume
import Definitions.hex_9c.hex_95.Def_Formalism_DivisorInequality_DivisorInequalityProofs_EvenDegreeWeightBounds
import Definitions.hex_92.hex_13.Def_Formalism_BranchSandwichDivisors_ChainDenominatorCoupled
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_af.hex_8b.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_PerEmbeddingCoupledBound
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_36.hex_4e.Thm_P2M_Formalism_L2_Indef_Examples__example_weights_pos_a3f753c69fc9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Inst
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Examples₂ Formalism.L2.DIV
open Formalism.LatticeIndexTer (ph)

theorem Formalism.L2.DIV.Inst.height_three (v0 : InfinitePlace K3) :
    Formalism.HN.htMap (Pi.basisFun K3 (Fin 1)) (fr K3 1) (Pi.basisFun K3 (Fin 1)).dualBasis
              (Formalism.HN.dualFrame (three.core (K := K3) (v0 := v0) (kap := 3) (by norm_num) example_weights_pos).cols.XE)
              ((three.core (K := K3) (v0 := v0) (kap := 3) (by norm_num) example_weights_pos).cols.col.B ()) ≤
      0 + ∑ j : Fin 2, (∑ _v : InfinitePlace K3, (![2, -1] : Fin 2 → ℝ) j) / (Fintype.card (InfinitePlace K3) : ℝ) -
        ∑ j, (three.num K3 v0 3 l4).l6 j - meanLog (three.core (K := K3) (v0 := v0) (kap := 3) (by norm_num) example_weights_pos).cols.κ := by sorry
