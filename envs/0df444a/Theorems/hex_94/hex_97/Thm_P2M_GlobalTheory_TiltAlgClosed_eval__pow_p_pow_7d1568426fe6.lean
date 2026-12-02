-- Prove2me | Theorems.hex_94.hex_97.Thm_P2M_GlobalTheory_TiltAlgClosed_eval__pow_p_pow_7d1568426fe6
-- name    : P2M_GlobalTheory_TiltAlgClosed_eval__pow_p_pow_7d1568426fe6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:21:22.921803+00:00
-- url     : https://prove2.me/theorems/9497b97b-c7d2-488e-ba8d-a0ca2f1aad3e
-- title:
--   P2 M Global Theory Tilt Alg Closed eval  pow p pow 7d1568426fe6: P2 M Global Theory Tilt Alg Closed eval  pow p pow 7d1568426fe6
-- statement:
--   The P2 M Global Theory Tilt Alg Closed eval  pow p pow 7d1568426fe6 construction uses the P2 M Global Theory Tilt Alg Closed eval  pow p pow 7d1568426fe6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L98-L105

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
variable {O : Type*} (K : Type*) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [IsAlgClosed K] [Algebra O K] [IsFractionRing O K] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : O)]
omit [IsDomain O] [ValuationRing O]

theorem P2M_GlobalTheory_TiltAlgClosed_eval__pow_p_pow_7d1568426fe6 (P : (PreTilt O p)[X]) (k n : ℕ) (x : ModP O p)
    (hx : P.eval₂ (PreTilt.coeff (n + k)) x = 0) :
    P.eval₂ (PreTilt.coeff n) (x ^ p ^ k) = 0 := by sorry

alias «GlobalTheory».«TiltAlgClosed».«eval₂_pow_p_pow» := P2M_GlobalTheory_TiltAlgClosed_eval__pow_p_pow_7d1568426fe6
