-- Prove2me | Theorems.hex_7a.hex_f6.Thm_Formalism_L2_DIV_Inst_chOne_isom
-- name    : Formalism.L2.DIV.Inst.chOne_isom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:58:35.578596+00:00
-- url     : https://prove2.me/theorems/7af63041-b6f5-5380-88e0-754180d494cc
-- title:
--   Inst: ch One isom
-- statement:
--   The Inst construction uses the ch One isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean#L1843-L1853
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean#L1843-L1853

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

theorem Formalism.L2.DIV.Inst.chOne_isom (v0 : InfinitePlace K3) :
    ∀ (v : InfinitePlace K3) (x : Fin ((chOne v0).c ⟨0, by omega⟩) → K3),
      Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K3 (Fin ((chOne v0).c ⟨(ptQ 0 (fun _ => 1) 1 1).n + 1, by show 0 + 1 < 1 + 1; omega⟩)))
                ((chOne v0).X ⟨(ptQ 0 (fun _ => 1) 1 1).n + 1, by show 0 + 1 < 1 + 1; omega⟩) v
                ((chainMat (chOne v0).Kj ⟨(ptQ 0 (fun _ => 1) 1 1).n + 1, by show 0 + 1 < 1 + 1; omega⟩).mulVec x) =
        Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K3 (Fin ((chOne v0).c ⟨0, by omega⟩))) ((chOne v0).X ⟨0, by omega⟩) v x := by sorry
