-- Prove2me | Theorems.hex_a4.hex_cd.Thm_GlobalTheory_NilThicken_ker_inl_le_map_ker_of_isPushout
-- name    : GlobalTheory.NilThicken.ker_inl_le_map_ker_of_isPushout
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:31.777934+00:00
-- url     : https://prove2.me/theorems/a4cd989b-e98a-4147-91cf-0a4a6137dddd
-- title:
--   Nil Thicken: ker inl le map ker of is Pushout
-- statement:
--   The Nil Thicken construction uses the ker inl le map ker of is Pushout property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNilpotentKerApp.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNilpotentKerApp.lean#L9-L25

import Mathlib
import Definitions.hex_11.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutAppLEOfIsPullbackOfIsAffine
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentKerApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
open GlobalTheory GlobalTheory.NilThicken

theorem GlobalTheory.NilThicken.ker_inl_le_map_ker_of_isPushout {A B C D : CommRingCat.{0}} {a : A ⟶ B} {c : A ⟶ C}
    {b : B ⟶ D} {d : C ⟶ D} (h : IsPushout a c b d) (hc : Function.Surjective c.hom) :
    RingHom.ker b.hom ≤ Ideal.map a.hom (RingHom.ker c.hom) := by sorry
