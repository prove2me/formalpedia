-- Prove2me | Theorems.hex_a7.hex_b6.Thm_PositivityTheory_LocInh_IsFrac_frob_injective
-- name    : PositivityTheory.LocInh.IsFrac.frob_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:50:43.155465+00:00
-- url     : https://prove2.me/theorems/a7b6612f-52c7-5486-869b-0c37a2ccaf40
-- title:
--   Is Frac: frob injective
-- statement:
--   The Is Frac construction uses the frob injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L24-L34

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem PositivityTheory.LocInh.IsFrac.frob_injective {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} {a t : A}
    (hf : IsFrac f a t) (hi : Function.Injective f) {F : B →+* B} {g : A →+* A}
    (hF : ∀ x, F (f x) = f (g x)) (hg : Function.Injective g) : Function.Injective F := by sorry
