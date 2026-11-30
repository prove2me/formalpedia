-- Prove2me | Theorems.hex_67.hex_6f.Thm_GlobalTheory_GfTop_finiteAdeleRingAway_totallyDisconnectedSpace
-- name    : GlobalTheory.GfTop.finiteAdeleRingAway_totallyDisconnectedSpace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:04:13.706771+00:00
-- url     : https://prove2.me/theorems/676f06e3-9706-4dbb-b4a7-a6759e0b0e1f
-- title:
--   Gf Top: finite Adele Ring Away totally Disconnected Space
-- statement:
--   The Gf Top construction uses the finite Adele Ring Away totally Disconnected Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/T2SpaceAfP.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/T2SpaceAfP.lean#L115-L118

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
open GlobalTheory.LKTrip IsDedekindDomain
variable (p : ℕ)

theorem GlobalTheory.GfTop.finiteAdeleRingAway_totallyDisconnectedSpace : TotallyDisconnectedSpace (AfP p) := by sorry
