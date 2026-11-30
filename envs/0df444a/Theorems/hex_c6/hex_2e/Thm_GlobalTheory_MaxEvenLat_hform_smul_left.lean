-- Prove2me | Theorems.hex_c6.hex_2e.Thm_GlobalTheory_MaxEvenLat_hform_smul_left
-- name    : GlobalTheory.MaxEvenLat.hform_smul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:57:39.773537+00:00
-- url     : https://prove2.me/theorems/c62e6783-7781-5b34-84c2-08e140604fe1
-- title:
--   Max Even Lat: hform smul left
-- statement:
--   The Max Even Lat construction uses the hform smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeAdelic.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeAdelic.lean#L18-L22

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

theorem GlobalTheory.MaxEvenLat.hform_smul_left (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A) (c : A) (x y : Fin n → A) :
    hform σ J (c • x) y = σ c * hform σ J x y := by sorry
