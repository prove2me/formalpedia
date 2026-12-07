-- Prove2me | Theorems.hex_78.hex_ae.Thm_GlobalTheory_PlaceTensorStep_wAt_wAt_self
-- name    : GlobalTheory.PlaceTensorStep.wAt_wAt_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:50:21.877265+00:00
-- url     : https://prove2.me/theorems/78ae51bf-703a-5d14-812d-75c82d4367cd
-- title:
--   Place Tensor Step: w At w At self
-- statement:
--   The Place Tensor Step construction uses the w At w At self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PureTensorUpdateFactorFromBaseVector.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PureTensorUpdateFactorFromBaseVector.lean#L26-L30

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_6e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorFinitePlaceHeisenbergSumBaseVectorStatement
import Definitions.hex_e2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorRealPlaceEqHeisenbergIntegralBaseStatement
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmAdeleIdempotentOfPlacePropertiesStatement
import Definitions.hex_3e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorPureTensorPlaceByPlaceStatement
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_94.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorUpdateFactorFromBaseVector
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
open GlobalTheory GlobalTheory.PlaceTensorStep

theorem GlobalTheory.PlaceTensorStep.wAt_wAt_self {D : D7} {m n : ℕ} (p : Place D) (w : Mx D m n) : wAt p (wAt p w) = wAt p w := by sorry
