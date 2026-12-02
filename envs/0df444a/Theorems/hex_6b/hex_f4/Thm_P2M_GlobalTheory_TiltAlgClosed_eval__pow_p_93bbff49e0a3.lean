-- Prove2me | Theorems.hex_6b.hex_f4.Thm_P2M_GlobalTheory_TiltAlgClosed_eval__pow_p_93bbff49e0a3
-- name    : P2M_GlobalTheory_TiltAlgClosed_eval__pow_p_93bbff49e0a3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:21:30.559635+00:00
-- url     : https://prove2.me/theorems/6bf4fbf5-c225-4155-a289-3397dfa9b812
-- title:
--   P2 M Global Theory Tilt Alg Closed eval  pow p 93bbff49e0a3: P2 M Global Theory Tilt Alg Closed eval  pow p 93bbff49e0a3
-- statement:
--   The P2 M Global Theory Tilt Alg Closed eval  pow p 93bbff49e0a3 construction uses the P2 M Global Theory Tilt Alg Closed eval  pow p 93bbff49e0a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L86-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L86-L95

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

theorem P2M_GlobalTheory_TiltAlgClosed_eval__pow_p_93bbff49e0a3 (P : (PreTilt O p)[X]) (n : ℕ) (x : ModP O p)
    (hx : P.eval₂ (PreTilt.coeff (n + 1)) x = 0) :
    P.eval₂ (PreTilt.coeff n) (x ^ p) = 0 := by sorry

alias «GlobalTheory».«TiltAlgClosed».«eval₂_pow_p» := P2M_GlobalTheory_TiltAlgClosed_eval__pow_p_93bbff49e0a3
