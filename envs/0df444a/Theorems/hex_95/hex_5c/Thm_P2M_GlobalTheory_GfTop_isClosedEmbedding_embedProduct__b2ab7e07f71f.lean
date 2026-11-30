-- Prove2me | Theorems.hex_95.hex_5c.Thm_P2M_GlobalTheory_GfTop_isClosedEmbedding_embedProduct__b2ab7e07f71f
-- name    : P2M_GlobalTheory_GfTop_isClosedEmbedding_embedProduct__b2ab7e07f71f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:53.220516+00:00
-- url     : https://prove2.me/theorems/955ccb64-a40b-5265-be5f-5e1dc34faf12
-- title:
--   P2 M Global Theory Gf Top is Closed Embedding embed Product  b2ab7e07f71f: P2 M Global Theory Gf Top is Closed Embedding embed Product  b2ab7e07f71f
-- statement:
--   The P2 M Global Theory Gf Top is Closed Embedding embed Product  b2ab7e07f71f construction uses the P2 M Global Theory Gf Top is Closed Embedding embed Product  b2ab7e07f71f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/T2SpaceAfP.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/T2SpaceAfP.lean#L24-L38

import Mathlib
import Definitions.hex_ef.hex_68.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_T2SpaceAfP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKTrip GlobalTheory.HTBetti GlobalTheory.Kg IsDedekindDomain
open scoped TensorProduct Matrix.Norms.L2Operator RestrictedProduct
noncomputable section
open Topology
open GlobalTheory GlobalTheory.GfTop

theorem P2M_GlobalTheory_GfTop_isClosedEmbedding_embedProduct__b2ab7e07f71f (A : Type*) [TopologicalSpace A] [Monoid A] [ContinuousMul A] [T2Space A] :
    IsClosedEmbedding (Units.embedProduct A) := by sorry

alias «GlobalTheory».«GfTop».«isClosedEmbedding_embedProduct'» := P2M_GlobalTheory_GfTop_isClosedEmbedding_embedProduct__b2ab7e07f71f
