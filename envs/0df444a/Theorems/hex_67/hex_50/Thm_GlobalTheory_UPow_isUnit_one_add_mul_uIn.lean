-- Prove2me | Theorems.hex_67.hex_50.Thm_GlobalTheory_UPow_isUnit_one_add_mul_uIn
-- name    : GlobalTheory.UPow.isUnit_one_add_mul_uIn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:24:23.471669+00:00
-- url     : https://prove2.me/theorems/67500f0e-1347-5b4e-94a4-832be088b062
-- title:
--   UPow: is Unit one add mul u In
-- statement:
--   The UPow construction uses the is Unit one add mul u In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsVariablePowSmulEqZeroOfFiniteLength.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsVariablePowSmulEqZeroOfFiniteLength.lean#L11-L28

import Mathlib
import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_09.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsVariablePowSmulEqZeroOfFiniteLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker
open GlobalTheory GlobalTheory.UPow
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]

theorem GlobalTheory.UPow.isUnit_one_add_mul_uIn (f : A O K) : IsUnit (1 + f * uIn (A O K)) := by sorry
