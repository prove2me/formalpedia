-- Prove2me | Theorems.hex_8d.hex_37.Thm_GlobalTheory_BigOn_Exp_SerBase_exists_of_integral
-- name    : GlobalTheory.BigOn.Exp.SerBase.exists_of_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:56:54.806964+00:00
-- url     : https://prove2.me/theorems/8d374c36-087f-575d-8f77-b6fc95fe1ac3
-- title:
--   Ser Base: exists of integral
-- statement:
--   The Ser Base construction uses the exists of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseLowerBound.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseLowerBound.lean#L34-L48

import Mathlib
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRowsStatement
import Definitions.hex_ea.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadInjectiveStatement
import Definitions.hex_3e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSmallGenerationStatement
import Definitions.hex_94.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelRationalityAtPlaceStatement
import Definitions.hex_30.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRationalityAtPlaceStatement
import Definitions.hex_4d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumSeriesUnitTimesKernelSeriesStatement
import Definitions.hex_4e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementMovesCoefficientLatticeByPrimePowStatement
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelTraceAlgebraicAtLowestTypesStatement
import Definitions.hex_eb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntersectionAtPlaceStatement
import Definitions.hex_a1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonReadableAtPlaceStatement
import Definitions.hex_66.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OwnPrimeIsUnitAtPlaceStatement
import Definitions.hex_3f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeSubmoduleStableStatement
import Definitions.hex_84.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLowerBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_f9.Thm_GlobalTheory_SpecialTorsion_exists_of_integral
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT Formalism.IndefR.Datum GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.OnCmp
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp Formalism.L2.Theta GlobalTheory.ExportSeries GlobalTheory.ConjTwist GlobalTheory.FlatVecSum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase

theorem GlobalTheory.BigOn.Exp.SerBase.exists_of_integral {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (e : FractionRing O →+* ℂ) {N : ℕ}
    (hN : IsUnit (N : O)) {b : FractionRing O} {k : ℕ} (h : IsIntegral ℤ ((N : ℂ) ^ k * e b)) :
    ∃ o : O, algebraMap O (FractionRing O) o = b := by sorry
