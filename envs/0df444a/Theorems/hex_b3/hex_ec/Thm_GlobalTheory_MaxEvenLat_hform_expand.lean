-- Prove2me | Theorems.hex_b3.hex_ec.Thm_GlobalTheory_MaxEvenLat_hform_expand
-- name    : GlobalTheory.MaxEvenLat.hform_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:51:08.173813+00:00
-- url     : https://prove2.me/theorems/b3ec21b7-260b-4533-9470-2296006e1e1c
-- title:
--   Max Even Lat: hform expand
-- statement:
--   The Max Even Lat construction uses the hform expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeAdelic.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeAdelic.lean#L43-L48

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.MaxEvenLat
open Formalism.UG
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.MaxEvenLat.hform_expand (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A) (l l' x : Fin n → A) (c c' : A) :
    hform σ J (l + c • x) (l' + c' • x) = hform σ J l l' + c' * hform σ J l x
      + σ c * hform σ J x l' + σ c * (c' * hform σ J x x) := by sorry
