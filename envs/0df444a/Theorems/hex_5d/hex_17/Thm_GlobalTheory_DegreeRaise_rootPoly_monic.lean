-- Prove2me | Theorems.hex_5d.hex_17.Thm_GlobalTheory_DegreeRaise_rootPoly_monic
-- name    : GlobalTheory.DegreeRaise.rootPoly_monic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:24:52.145335+00:00
-- url     : https://prove2.me/theorems/5d175c7a-0706-4466-ba46-ce657887b896
-- title:
--   Degree Raise: root Poly monic
-- statement:
--   The Degree Raise construction uses the root Poly monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsotypicMonodromyPolynomialsRaiseDegree.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsotypicMonodromyPolynomialsRaiseDegree.lean#L24-L25

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_12.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegreeStatement
import Definitions.hex_8a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicMonodromyPolynomialsRaiseDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.DegreeRaise
open GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds

theorem GlobalTheory.DegreeRaise.rootPoly_monic (T : Finset ℕ) : (rootPoly T).Monic := by sorry
