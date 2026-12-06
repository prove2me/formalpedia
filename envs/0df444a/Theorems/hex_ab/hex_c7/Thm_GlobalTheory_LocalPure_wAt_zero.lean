-- Prove2me | Theorems.hex_ab.hex_c7.Thm_GlobalTheory_LocalPure_wAt_zero
-- name    : GlobalTheory.LocalPure.wAt_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:12:21.210756+00:00
-- url     : https://prove2.me/theorems/abc7542b-ce98-5921-9ea1-6c7a7a64250b
-- title:
--   Local Pure: w At zero
-- statement:
--   The Local Pure construction uses the w At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsPureTensorBaseVectorAndLocalFactor.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsPureTensorBaseVectorAndLocalFactor.lean#L27-L28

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
import Theorems.hex_bb.hex_a5.Thm_GlobalTheory_LatticeLocal_wAt_zero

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

theorem GlobalTheory.LocalPure.wAt_zero {m n : ℕ} (p : Place D) : wAt p (0 : Mx D m n) = 0 := by sorry
