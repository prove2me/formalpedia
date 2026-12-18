-- Prove2me | Theorems.hex_ac.hex_80.Thm_P2M_GlobalTheory_ScalAA_vw_int_nonneg__bd0beda4074a
-- name    : P2M_GlobalTheory_ScalAA_vw_int_nonneg__bd0beda4074a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:42:02.031426+00:00
-- url     : https://prove2.me/theorems/ac801465-733b-5510-b9ff-d680df22ba2c
-- title:
--   P2 M Global Theory Scal AA vw int nonneg  bd0beda4074a: P2 M Global Theory Scal AA vw int nonneg  bd0beda4074a
-- statement:
--   The P2 M Global Theory Scal AA vw int nonneg  bd0beda4074a construction uses the P2 M Global Theory Scal AA vw int nonneg  bd0beda4074a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteInfiniteScalarBounds.lean#L147-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteInfiniteScalarBounds.lean#L147-L150

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_16.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfiniteScalarBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.ScalAA
open IsDedekindDomain NumberField Formalism.BasicNotions
open Formalism.DivisionValues (vw lw)
open scoped nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_ScalAA_vw_int_nonneg__bd0beda4074a (w : HeightOneSpectrum (𝓞 E)) (z : 𝓞 E) : 0 ≤ vw w (z : E) := by sorry

alias «GlobalTheory».«ScalAA».«vw_int_nonneg'» := P2M_GlobalTheory_ScalAA_vw_int_nonneg__bd0beda4074a
