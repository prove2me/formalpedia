-- Prove2me | Theorems.hex_c8.hex_73.Thm_GlobalTheory_GfTop_finiteAdeleRingAway_locallyCompactSpace
-- name    : GlobalTheory.GfTop.finiteAdeleRingAway_locallyCompactSpace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:54:15.203456+00:00
-- url     : https://prove2.me/theorems/c8736b08-988a-5cec-9851-bbab6f5f036a
-- title:
--   Gf Top: finite Adele Ring Away locally Compact Space
-- statement:
--   The Gf Top construction uses the finite Adele Ring Away locally Compact Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/T2SpaceAfP.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/T2SpaceAfP.lean#L111-L113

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

theorem GlobalTheory.GfTop.finiteAdeleRingAway_locallyCompactSpace : LocallyCompactSpace (AfP p) := by sorry
