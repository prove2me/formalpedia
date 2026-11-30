-- Prove2me | Theorems.hex_d9.hex_8d.Thm_GlobalTheory_TiltAlgClosed_exists_prod_dvd_pow
-- name    : GlobalTheory.TiltAlgClosed.exists_prod_dvd_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:43:08.358207+00:00
-- url     : https://prove2.me/theorems/d98d9ce3-9daf-5a59-9960-82c9832f407f
-- title:
--   Tilt Alg Closed: exists prod dvd pow
-- statement:
--   The Tilt Alg Closed construction uses the exists prod dvd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L9-L24

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem GlobalTheory.TiltAlgClosed.exists_prod_dvd_pow {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    (s : Multiset O) : s = 0 ∨ ∃ a ∈ s, s.prod ∣ a ^ Multiset.card s := by sorry
