-- Prove2me | Theorems.hex_8b.hex_f4.Thm_GlobalTheory_FieldPair_IsEtTower_refl
-- name    : GlobalTheory.FieldPair.IsEtTower.refl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:48.756821+00:00
-- url     : https://prove2.me/theorems/8bf4f011-2536-51c1-92b0-b3ce512dc015
-- title:
--   Is Et Tower: refl
-- statement:
--   The Is Et Tower construction uses the refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotDominatesTopPlace.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotDominatesTopPlace.lean#L36-L52

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]

theorem GlobalTheory.FieldPair.IsEtTower.refl {c : k →+* K} {R : Subring K} (h : IsLocModel c R)
    (h' : IsIntegrallyClosed R) :
    IsEtTower c R c R (RingHom.id R) (RingHom.id R) (Fin.elim0 : Fin 0 → R) := by sorry
