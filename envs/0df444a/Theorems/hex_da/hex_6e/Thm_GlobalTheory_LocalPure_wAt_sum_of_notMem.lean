-- Prove2me | Theorems.hex_da.hex_6e.Thm_GlobalTheory_LocalPure_wAt_sum_of_notMem
-- name    : GlobalTheory.LocalPure.wAt_sum_of_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:11:43.646073+00:00
-- url     : https://prove2.me/theorems/da6ed1fb-b201-5654-9b67-f9a38991b889
-- title:
--   Local Pure: w At sum of not Mem
-- statement:
--   The Local Pure construction uses the w At sum of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsPureTensorBaseVectorAndLocalFactor.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsPureTensorBaseVectorAndLocalFactor.lean#L39-L45

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaLocalFactorsStableHeisenbergAwayStatement
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmAdeleIdempotentOfPlacePropertiesStatement
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_c3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergCompressionFinitePlaceLatticeVacuaScalStatement
import Definitions.hex_bf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergCompressionRealPlaceFockVacuaScalarStatement
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixComponentAtPlaceMemCompletedLatticeStatement
import Definitions.hex_ec.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqSumWeilComponentsAddTwoSmulLatticeStatement
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsPureTensorBaseVectorAndLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalPure
variable {D : D7}

theorem GlobalTheory.LocalPure.wAt_sum_of_notMem {m n : ℕ} {p : Place D} {P : Finset (Place D)} (h : p ∉ P) (x : Mx D m n) :
    wAt p (∑ r ∈ P, wAt r x) = 0 := by sorry
