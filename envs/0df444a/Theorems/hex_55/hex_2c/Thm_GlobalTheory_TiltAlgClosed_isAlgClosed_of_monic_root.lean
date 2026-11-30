-- Prove2me | Theorems.hex_55.hex_2c.Thm_GlobalTheory_TiltAlgClosed_isAlgClosed_of_monic_root
-- name    : GlobalTheory.TiltAlgClosed.isAlgClosed_of_monic_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:42:58.131656+00:00
-- url     : https://prove2.me/theorems/552c5ecd-3be3-5945-8c9f-69f9b412384d
-- title:
--   Tilt Alg Closed: is Alg Closed of monic root
-- statement:
--   The Tilt Alg Closed construction uses the is Alg Closed of monic root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L149-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L149-L173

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

theorem GlobalTheory.TiltAlgClosed.isAlgClosed_of_monic_root (A L : Type*) [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    [IsFractionRing A L] (h : ∀ P : A[X], P.Monic → P.natDegree ≠ 0 → ∃ x, P.eval x = 0) :
    IsAlgClosed L := by sorry
