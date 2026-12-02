-- Prove2me | Theorems.hex_8d.hex_42.Thm_LateralTheory_EWeil_AbsorbPf_comp_val
-- name    : LateralTheory.EWeil.AbsorbPf.comp_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:35:59.147102+00:00
-- url     : https://prove2.me/theorems/8d42ec8c-ade4-5f89-87fb-76d49c9f4ccc
-- title:
--   Absorb Pf: comp val
-- statement:
--   The Absorb Pf construction uses the comp val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsorbPf.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsorbPf.lean#L54-L55

import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf
variable {A : CommRingCat.{0}} {Ω : Type} [Field Ω] (ι : A →+* Ω) {N : Type} (M : N → CommRingCat.{0})
  (tM : ∀ n, A ⟶ M n)
variable {ι M tM}

theorem LateralTheory.EWeil.AbsorbPf.comp_val {X Y Z : Obj ι M tM} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (show Hm X Z from f ≫ g).1 = (show Hm X Y from f).1 ≫ (show Hm Y Z from g).1 := by sorry

attribute [defeq] LateralTheory.EWeil.AbsorbPf.comp_val
