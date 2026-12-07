-- Prove2me | Theorems.hex_8b.hex_ef.Thm_GlobalTheory_PlaceTensor_PureScalar_wAt_zero
-- name    : GlobalTheory.PlaceTensor.PureScalar.wAt_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:19:13.653304+00:00
-- url     : https://prove2.me/theorems/8bef8be3-9b6a-51d7-be06-0483789fc013
-- title:
--   Pure Scalar: w At zero
-- statement:
--   The Pure Scalar construction uses the w At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PureTensorInnerProductEqFinprodLocalInnerProduct.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PureTensorInnerProductEqFinprodLocalInnerProduct.lean#L23-L24

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmAdeleIdempotentOfPlacePropertiesStatement
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_c5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsPureTensorBaseVectorAndLocalFactorStatement
import Definitions.hex_c5.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniquePureTensorRestrictedFamilyStatement
import Definitions.hex_3e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorPureTensorPlaceByPlaceStatement
import Definitions.hex_49.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorUpdateFactorFromBaseVectorStatement
import Definitions.hex_0a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorInnerProductEqFinprodLocalInnerProduct
import Theorems.hex_bb.hex_a5.Thm_GlobalTheory_LatticeLocal_wAt_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_LocalPure_wAt_zero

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
open GlobalTheory GlobalTheory.PlaceTensor GlobalTheory.PlaceTensor.PureScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.PlaceTensor.PureScalar.wAt_zero {m n : ℕ} (p : Place D) : wAt p (0 : Mx D m n) = 0 := by sorry
