-- Prove2me | Theorems.hex_b5.hex_ca.Thm_GlobalTheory_TiltAlgClosed_sharpRoot_pow
-- name    : GlobalTheory.TiltAlgClosed.sharpRoot_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:46:10.815298+00:00
-- url     : https://prove2.me/theorems/b5ca6aab-75fa-568c-9739-cc1e89318168
-- title:
--   Tilt Alg Closed: sharp Root pow
-- statement:
--   The Tilt Alg Closed construction uses the sharp Root pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L190-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L190-L191

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Ideal
open GlobalTheory GlobalTheory.TiltAlgClosed
variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O]
omit [IsDomain O] [ValuationRing O]

theorem GlobalTheory.TiltAlgClosed.sharpRoot_pow (x : PreTilt O p) (n : ℕ) : sharpRoot x n ^ p ^ n = x.untilt := by sorry
