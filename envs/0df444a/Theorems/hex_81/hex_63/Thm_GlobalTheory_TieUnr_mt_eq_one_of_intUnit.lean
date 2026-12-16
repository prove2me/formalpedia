-- Prove2me | Theorems.hex_81.hex_63.Thm_GlobalTheory_TieUnr_mt_eq_one_of_intUnit
-- name    : GlobalTheory.TieUnr.mt_eq_one_of_intUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:28:53.067738+00:00
-- url     : https://prove2.me/theorems/8163bdc9-3c00-5939-8007-9b91c091ae01
-- title:
--   Tie Unr: mt eq one of int Unit
-- statement:
--   The Tie Unr construction uses the mt eq one of int Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelStepCharacterEqOneIntegralUnitary.lean#L23-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelStepCharacterEqOneIntegralUnitary.lean#L23-L108

import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_de.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonAdjointHeckeOperatorEqDualLabel
import Definitions.hex_ce.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivialStatement
import Definitions.hex_c2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OpenCharacterEqOneOfIntegralUnitOneAtRamifiedStatement
import Definitions.hex_61.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AfIsoEqZeroIffStatement
import Definitions.hex_a9.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTypePrimeUnderEqStatement
import Definitions.hex_28.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnPrimeToBasePrimePreservesCommonPlaceStatement
import Definitions.hex_c3.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceComponentEqOneIffComponentsOverEqOneStatement
import Definitions.hex_90.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmDataConjIsConjOfStatement
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelStepCharacterEqOneIntegralUnitary
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.L2.Forms
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TieUnr
set_option maxHeartbeats 4000000

theorem GlobalTheory.TieUnr.mt_eq_one_of_intUnit : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ i < D.R.m, ∀ y : (letI := D.host.cmStar; Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm), Matrix.GeneralLinearGroup.det y.1 ∈ intU D.host.F D.host.E → (∀ v, UnderSB t μ v → Formalism.UG.prV (E := D.host.E) v ((Matrix.GeneralLinearGroup.det y.1 : (AfE D.host.F D.host.E)ˣ) : AfE D.host.F D.host.E) = 1) → (t.O u μ).mt (i + 1) (dtU y) = 1) := by sorry
